"""Import Foltz's published problem definitions and the accepted spectral lemmas from their pinned blobs."""
from hashlib import sha1
from pathlib import Path
import sys

def checked(path, digest):
    data = path.read_bytes()
    assert sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == digest
    return data.decode()

def extract(repo, dest):
    name = "oeis-a401899.lean"
    statement = checked(repo / "statements" / name,"66333546271f63e11133d95446bdc2c6806300dd")
    proof = checked(repo / "proofs" / name,"8b557a49f1770fa97ab2d815a1bcb24492898d0e")
    assert statement.count("theorem main :") == 1 and statement.count(":= by\n  sorry") == 1
    statement = statement.replace("theorem main :", "def Target : Prop :=").replace(" := by\n  sorry", "")
    assert proof.count("type_of% @OMA.S_oeis_a401899.main") == 2
    proof = proof.replace("type_of% @OMA.S_oeis_a401899.main","OMA.S_oeis_a401899.Target")
    proof = proof.replace("import OMAStatements.S_oeis_a401899\n", "")
    (dest / "CycleSource.lean").write_text(statement + "\n" + proof)

if __name__ == "__main__":
    extract(Path(sys.argv[1]), Path(sys.argv[2]))
