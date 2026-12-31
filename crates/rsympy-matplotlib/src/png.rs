//! PNG files.

use miniz_oxide::deflate::compress_to_vec_zlib;
use miniz_oxide::inflate::decompress_to_vec_zlib_with_limit;

use crate::raster::Image;

const HEAD: [u8; 8] = [0x89, b'P', b'N', b'G', b'\r', b'\n', 0x1a, b'\n'];

fn check(parts: [&[u8]; 2]) -> u32 {
    let mut crc = !0u32;
    for byte in parts.into_iter().flatten() {
        crc ^= u32::from(*byte);
        for _ in 0..8 {
            crc = if crc & 1 == 1 {
                crc >> 1 ^ 0xedb8_8320
            } else {
                crc >> 1
            };
        }
    }
    !crc
}

fn chunk(out: &mut Vec<u8>, name: &[u8; 4], data: &[u8]) {
    out.extend((data.len() as u32).to_be_bytes());
    out.extend(name);
    out.extend(data);
    out.extend(check([name, data]).to_be_bytes());
}

fn paeth(a: u8, b: u8, c: u8) -> u8 {
    let [x, y, z] = [a, b, c].map(i32::from);
    let p = x + y - z;
    let (pa, pb, pc) = ((p - x).abs(), (p - y).abs(), (p - z).abs());
    if pa <= pb && pa <= pc {
        a
    } else if pb <= pc {
        b
    } else {
        c
    }
}

impl Image {
    pub fn png(&self, dpi: f64) -> Vec<u8> {
        let mut head = vec![];
        head.extend((self.width as u32).to_be_bytes());
        head.extend((self.height as u32).to_be_bytes());
        head.extend([8, 6, 0, 0, 0]);
        // (each line as what differs from the one above)
        let mut data = vec![];
        for y in 0..self.height {
            data.push(2);
            for x in 0..self.width {
                let at = y * self.width + x;
                let above = if y == 0 {
                    [0; 4]
                } else {
                    self.pixels[at - self.width]
                };
                for (a, b) in self.pixels[at].iter().zip(above) {
                    data.push(a.wrapping_sub(b));
                }
            }
        }
        let per_metre = ((dpi / 0.0254 + 0.5) as u32).to_be_bytes();
        let size = [&per_metre[..], &per_metre, &[1]].concat();
        let mut out = HEAD.to_vec();
        chunk(&mut out, b"IHDR", &head);
        chunk(&mut out, b"pHYs", &size);
        chunk(&mut out, b"IDAT", &compress_to_vec_zlib(&data, 6));
        chunk(&mut out, b"IEND", &[]);
        out
    }

    /// Reads a file; `None` where it is none, or of a kind that is not read:
    /// with more than 8 bits, or in several passes.
    pub fn read(file: &[u8]) -> Option<Image> {
        let mut rest = file.strip_prefix(&HEAD)?;
        let (mut head, mut palette, mut clear, mut data) = (vec![], vec![], vec![], vec![]);
        while rest.len() >= 12 {
            let long = u32::from_be_bytes(rest[..4].try_into().ok()?) as usize;
            let body = rest.get(8..8 + long)?;
            match &rest[4..8] {
                b"IHDR" => head = body.to_vec(),
                b"PLTE" => palette = body.to_vec(),
                b"tRNS" => clear = body.to_vec(),
                b"IDAT" => data.extend(body),
                _ => {}
            }
            rest = rest.get(12 + long..)?;
        }
        let number = |i: usize| -> Option<usize> {
            Some(u32::from_be_bytes(head.get(i..i + 4)?.try_into().ok()?) as usize)
        };
        let (width, height) = (number(0)?, number(4)?);
        let &[bits, kind, _, _, passes] = head.get(8..13)? else {
            return None;
        };
        let known = bits == 8 || matches!((bits, kind), (1 | 2 | 4, 0 | 3));
        if !known || passes != 0 || width == 0 || height == 0 {
            return None;
        }
        let bits = usize::from(bits);
        let channels = match kind {
            0 | 3 => 1,
            2 => 3,
            4 => 2,
            6 => 4,
            _ => return None,
        };
        let long = (width * channels * bits).div_ceil(8);
        // (the size that the file states may be far more than what it has)
        let size = height.checked_mul(long + 1)?;
        let data = decompress_to_vec_zlib_with_limit(&data, size).ok()?;
        if data.len() != size {
            return None;
        }
        let step = (channels * bits).div_ceil(8);
        let mut above = vec![0u8; long];
        let mut pixels = Vec::with_capacity(width * height);
        for y in 0..height {
            let line = data.get(y * (long + 1)..(y + 1) * (long + 1))?;
            let mut now = line[1..].to_vec();
            for i in 0..long {
                let left = if i >= step { now[i - step] } else { 0 };
                let corner = if i >= step { above[i - step] } else { 0 };
                let add = match line[0] {
                    0 => 0,
                    1 => left,
                    2 => above[i],
                    3 => ((u16::from(left) + u16::from(above[i])) / 2) as u8,
                    4 => paeth(left, above[i], corner),
                    _ => return None,
                };
                now[i] = now[i].wrapping_add(add);
            }
            let value = |i: usize| -> u8 {
                if bits == 8 {
                    return now[i];
                }
                let at = i * bits;
                let shift = 8 - bits - at % 8;
                now[at / 8] >> shift & ((1 << bits) - 1)
            };
            for x in 0..width {
                let v = |k: usize| value(x * channels + k);
                let whole = 255 / ((1u16 << bits) - 1) as u8;
                let two = |i: usize| clear.get(i).map(|b| u16::from(*b));
                let is_clear = |k: usize, v: u8| two(2 * k + 1) == Some(u16::from(v));
                pixels.push(match kind {
                    0 => {
                        let g = v(0) * whole;
                        [g, g, g, if is_clear(0, v(0)) { 0 } else { 255 }]
                    }
                    2 => {
                        let c = [v(0), v(1), v(2)];
                        let none = (0..3).all(|k| is_clear(k, c[k]));
                        [c[0], c[1], c[2], if none { 0 } else { 255 }]
                    }
                    3 => {
                        let i = usize::from(v(0));
                        let c = palette.get(3 * i..3 * i + 3)?;
                        let a = clear.get(i).copied().unwrap_or(255);
                        [c[0], c[1], c[2], a]
                    }
                    4 => [v(0), v(0), v(0), v(1)],
                    _ => [v(0), v(1), v(2), v(3)],
                });
            }
            above = now;
        }
        Some(Image {
            width,
            height,
            pixels,
        })
    }

    /// `testing.compare`: how far two pictures of one size are apart, and ten
    /// times the difference of each pixel.
    pub fn difference(&self, other: &Image) -> (f64, Image) {
        let opaque = |i: &Image| i.pixels.iter().all(|p| p[3] == 255);
        let channels = if opaque(self) && opaque(other) { 3 } else { 4 };
        let mut sum = 0u64;
        let mut out = self.clone();
        for ((a, b), o) in self.pixels.iter().zip(&other.pixels).zip(&mut out.pixels) {
            for k in 0..channels {
                let d = u32::from(a[k].abs_diff(b[k]));
                sum += u64::from(d * d);
                o[k] = (10 * d).min(255) as u8;
            }
            o[3] = 255;
        }
        let n = (channels * self.pixels.len()) as f64;
        ((sum as f64 / n).sqrt(), out)
    }

    /// All of it can be seen: the picture has three channels.
    pub fn is_opaque(&self) -> bool {
        self.pixels.iter().all(|p| p[3] == 255)
    }
}
