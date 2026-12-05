"""Extract the published binary divisibility lemmas from their verified Git blob."""
from hashlib import sha1
from pathlib import Path
import sys

def extract(repo, dest):
    path = repo / "proofs" / "oeis-a402341.lean"
    data = path.read_bytes()
    assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest() == "c9d871daa5706436171ee4f9ea9e523f18024044"
    text = data.decode()
    header = "import OMAStatements.S_oeis_a402341\n"
    marker = "/-- (1 + X + ... + X^15)^2 is good"
    assert text.startswith(header) and text.count(marker) == 1
    prefix = text.removeprefix(header).split(marker, 1)[0]
    (dest / "DyadicSource.lean").write_text("import Mathlib\n"+prefix+"\nend FFL_A402341\n")

if __name__ == "__main__":
    extract(Path(sys.argv[1]),Path(sys.argv[2]))
