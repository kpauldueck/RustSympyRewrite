"""Compare the pictures that rsympy writes with those of matplotlib, by hand:

    mkdir /tmp/pictures
    PICTURES=/tmp/pictures cargo test -p rsympy --test matplotlib_code
    python oracle/matplotlib_pictures.py /tmp/pictures

Prints for each script of matplotlib_scripts.txt how far the two are apart (the
root of the mean square, of 255). Letters are not fitted to the pixels in
rsympy, so a few units are usual.
"""

import io
import json
import pathlib
import sys

import numpy as np
from PIL import Image

import matplotlib.pyplot  # noqa: F401

import gen_diff_matplotlib_code as gen

folder = pathlib.Path(sys.argv[1])
for case in json.loads(gen.OUT.read_text())["cases"]:
    scope = {}
    gen.matplotlib.pyplot.close("all")
    exec(gen.BEFORE, scope)
    for code, _ in case["code"]:
        exec(code, scope)
    to = io.BytesIO()
    scope["fig"].savefig(to)
    want = np.asarray(Image.open(to).convert("RGBA"), float)
    got = np.asarray(Image.open(folder / f"{case['number']}.png").convert("RGBA"), float)
    if want.shape != got.shape:
        print(case["number"], want.shape, got.shape)
        continue
    far = np.sqrt(((want - got) ** 2).mean())
    Image.fromarray(np.uint8(np.hstack([want, got]))).save(folder / f"both{case['number']}.png")
    print(case["number"], round(far, 2), case["code"][0][0][:60])
