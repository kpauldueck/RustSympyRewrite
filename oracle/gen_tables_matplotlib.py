"""Generate the colours, the colour maps and the glyphs of matplotlib.

Run with a Python that has matplotlib, or nothing is written:

    python oracle/gen_tables_matplotlib.py

Writes crates/rsympy-matplotlib/src/generated.rs and
crates/rsympy-matplotlib/src/fonts.bin: outlines of the DejaVu fonts, in units
of the font, of the characters that labels are likely to have.
"""

import logging
import pathlib
import struct
import sys
import zlib

try:
    import matplotlib
    from fontTools.pens.recordingPen import DecomposingRecordingPen  # noqa: F401
    from fontTools.ttLib import TTFont
    from matplotlib import _mathtext, _mathtext_data, colors, font_manager, ft2font
except ImportError:
    print("matplotlib is not here: the tables stay as they are")
    sys.exit(0)

logging.getLogger("matplotlib").setLevel(logging.ERROR)
matplotlib.rcdefaults()
OUT = pathlib.Path(__file__).resolve().parent.parent / "crates/rsympy-matplotlib/src"
FONTS = pathlib.Path(matplotlib.get_data_path()) / "fonts/ttf"
# (name in the program, file)
FILES = [("rm", "DejaVuSans"), ("it", "DejaVuSans-Oblique"), ("bf", "DejaVuSans-Bold"),
         ("bfit", "DejaVuSans-BoldOblique"), ("tt", "DejaVuSansMono"), ("ex", "DejaVuSansDisplay"),
         ("stix", "STIXGeneral"), ("1", "STIXSizOneSymReg"), ("2", "STIXSizTwoSymReg"),
         ("3", "STIXSizThreeSymReg"), ("4", "STIXSizFourSymReg"), ("5", "STIXSizFiveSymReg"), ("cmsy", "cmsy10"),
         ("stixit", "STIXGeneralItalic"), ("stixbf", "STIXGeneralBol"), ("stixbfit", "STIXGeneralBolIta"),
         ("nonuni", "STIXNonUni"), ("nonuniit", "STIXNonUniIta"), ("nonunibf", "STIXNonUniBol")]
LIGATURES = [0xFB00, 0xFB01, 0xFB02, 0xFB03, 0xFB04]


def ranges(*pairs):
    return {c for a, b in pairs for c in range(a, b + 1)}


TEXT = ranges((0x20, 0x7E), (0xA0, 0x17F), (0x370, 0x3FF), (0x400, 0x45F), (0x2010, 0x2044), (0x20AC, 0x20AC)) | set(LIGATURES)
LATIN = ranges((0x20, 0x7E), (0xA0, 0x17F), (0x370, 0x3FF), (0x2010, 0x2026)) | set(LIGATURES)
SYMBOLS = ranges((0x2070, 0x209C), (0x2100, 0x214F), (0x2190, 0x21FF), (0x2200, 0x22FF), (0x2300, 0x230F),
                 (0x25A0, 0x25FF), (0x2660, 0x266F), (0x27E6, 0x27EB), (0x27F5, 0x27FF), (0x2A00, 0x2AFF), (0xFFFD, 0xFFFD))
MATH = {n for n in _mathtext_data.tex2uni.values() if n < 0x110000}


def substitutes():
    """The glyphs that formulas take from the STIX fonts.

    `(font, class, character)` to `(font, character)`; a class `*` stands for all.
    """
    math = _mathtext.DejaVuSansFonts(font_manager.FontProperties(), ft2font.LoadFlags.NO_HINTING)
    files = {file: name for name, file in FILES}
    out = {}
    for font in "rm it bf bfit tt normal bb cal scr frak".split():
        for c in sorted(MATH | TEXT | SYMBOLS):
            found = {}
            for kind in "rm it bf bfit normal".split():
                f, code, slanted = math._get_glyph(font, kind, chr(c))
                found[kind] = files[pathlib.Path(f.fname).stem], code, slanted
            if any(name.startswith(("stix", "nonuni")) for name, _, _ in found.values()):
                if len(set(found.values())) == 1:
                    found = {"*": found["rm"]}
                out |= {(font, kind, c): f for kind, f in found.items()}
    return out


def outline(font, name):
    """The points `(x, y, on)` of each contour, with the parts of a composite in place."""
    glyf = font["glyf"]
    points, ends, flags = glyf[name].getCoordinates(glyf)
    return [(int(x), int(y), f & 1) for (x, y), f in zip(points, flags)], list(ends)


def pairs(path, chars):
    """The kerning that the layout of a text applies, in units of the font."""
    f = ft2font.FT2Font(str(path))
    f.set_size(f.units_per_EM, 72)
    flags = ft2font.LoadFlags.NO_HINTING
    single = {}
    for c in chars:
        a, b = f._layout(chr(c) + "\u25cb", flags)
        single[c] = b.x
    for a in chars:
        # (one long line for each first letter)
        line = "".join(chr(a) + chr(b) + "\u25cb" for b in chars)
        items = list(f._layout(line, flags))
        if len(items) != 3 * len(chars):
            items = []
            for b in chars:
                got = list(f._layout(chr(a) + chr(b) + "\u25cb", flags))
                items += got if len(got) == 3 else [None] * 3
        for i, b in enumerate(chars):
            if items[3 * i] is None:
                continue
            kern = round(items[3 * i + 1].x - items[3 * i].x - single[a])
            if kern:
                yield a, b, kern


def write_fonts():
    out = bytearray(struct.pack("<B", len(FILES)))
    for name, file in FILES:
        path = FONTS / f"{file}.ttf"
        font = TTFont(path)
        cmap = font.getBestCmap()
        if name in ("rm", "it"):
            chars = TEXT | SYMBOLS | MATH
        elif name in ("bf", "bfit", "tt"):
            chars = ranges((0x20, 0x7E), (0xA0, 0xFF), (0x370, 0x3FF), (0x2212, 0x2212), (0x2018, 0x201D))
            if name == "bf":
                chars |= set(LIGATURES)
        elif name == "ex":
            chars = set(cmap)
        elif name == "cmsy":
            # (only the prime is taken from here)
            f = ft2font.FT2Font(str(path))
            cmap = {c: font.getGlyphName(g) for c, g in f.get_charmap().items()}
            chars = {0x30}
        elif name.startswith(("stix", "nonuni")):
            chars = {c for f, c, _ in SUBSTITUTES.values() if f == name}
        else:
            chars = set(cmap)
        chars = sorted(c for c in chars if c in cmap)
        f = ft2font.FT2Font(str(path))
        os2, hhea = f.get_sfnt_table("OS/2"), f.get_sfnt_table("hhea")
        metrics = ([os2["sTypoAscender"], os2["sTypoDescender"], os2["sTypoLineGap"]] if os2
                   else [hhea["ascent"], hhea["descent"], hhea["lineGap"]])
        out += struct.pack("<B", len(name)) + name.encode()
        out += struct.pack("<HhhhhH", f.units_per_EM, *metrics, f.underline_thickness, len(chars))
        for c in chars:
            glyph = cmap[c]
            points, ends = outline(font, glyph) if font["glyf"][glyph].numberOfContours else ([], [])
            out += struct.pack("<IHHB", c, font["hmtx"][glyph][0], len(points), len(ends))
            out += struct.pack(f"<{len(ends)}H", *ends)
            for x, y, on in points:
                out += struct.pack("<hh", x, y)
            bits = bytearray((len(points) + 7) // 8)
            for i, (_, _, on) in enumerate(points):
                bits[i // 8] |= on << (i % 8)
            out += bits
        kern = list(pairs(path, [c for c in chars if c in LATIN])) if name in ("rm", "it", "bf") else []
        out += struct.pack("<I", len(kern))
        for a, b, k in kern:
            out += struct.pack("<HHh", a, b, k)
        print(name, len(chars), "glyphs", len(kern), "pairs", len(out), "bytes")
    (OUT / "fonts.bin").write_bytes(zlib.compress(bytes(out), 9))


SUBSTITUTES = substitutes()


def number(x):
    return repr(float(x))


def write_colors():
    lines = ["// Generated by oracle/gen_tables_matplotlib.py. Do not edit.", "",
             "/// The names of colours, in order.", "#[rustfmt::skip]", "pub(crate) static NAMED: &[(&str, u32)] = &["]
    named = {**colors.CSS4_COLORS, **colors.TABLEAU_COLORS, **{k.replace("gray", "grey"): v for k, v in colors.TABLEAU_COLORS.items()}}
    for k, v in sorted(named.items()):
        lines.append(f'    ("{k}", 0x{v[1:].lower()}),')
    lines.append("];")
    for name in ("viridis", "jet"):
        table = matplotlib.colormaps[name](range(256))
        lines += ["", f"/// The colour map `{name}`.", "#[rustfmt::skip]",
                  f"pub(crate) static {name.upper()}: [[f64; 3]; 256] = ["]
        lines += ["    [" + ", ".join(number(x) for x in row[:3]) + "]," for row in table]
        lines.append("];")
    lines += ["", "/// TeX's names of symbols, in order.", "#[rustfmt::skip]", "pub(crate) static TEX: &[(&str, u32)] = &["]
    for k, v in sorted(_mathtext_data.tex2uni.items()):
        k = k.replace("\\", "\\\\").replace('"', '\\"')
        lines.append(f'    ("{k}", 0x{v:x}),')
    lines.append("];")
    runs = []
    for (font, kind, c), (name, code, slanted) in sorted(SUBSTITUTES.items()):
        key = (font, kind, name, slanted)
        if runs and runs[-1][0] == key and runs[-1][2] + 1 == c and runs[-1][3] + c - runs[-1][1] == code:
            runs[-1][2] = c
        else:
            runs.append([key, c, c, code])
    parser = _mathtext.Parser
    for name, what, items in [
            ("BINARY", "Binary operators", parser._binary_operators), ("RELATIONS", "Relations", parser._relation_symbols),
            ("ARROWS", "Arrows", parser._arrow_symbols), ("DELIMITERS", "What `\\\\left` takes", parser._delims),
            ("FUNCTIONS", "Names of functions", parser._function_names)]:
        items = ", ".join('"' + x.replace("\\", "\\\\") + '"' for x in sorted(items))
        lines += ["", f"/// {what}, in order.".replace("\\\\", "\\"), "#[rustfmt::skip]", f"pub(crate) static {name}: &[&str] = &[{items}];"]
    lines += ["", "/// What formulas take from the STIX fonts: font, class, first and last character,",
              "/// the font and the first character there, and whether it is slanted.", "#[rustfmt::skip]",
              "pub(crate) static STIX: &[(&str, &str, u32, u32, &str, u32, bool)] = &["]
    for (font, kind, name, slanted), a, b, code in runs:
        lines.append(f'    ("{font}", "{kind}", 0x{a:x}, 0x{b:x}, "{name}", 0x{code:x}, {str(slanted).lower()}),')
    lines.append("];")
    (OUT / "generated.rs").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    write_colors()
    write_fonts()
