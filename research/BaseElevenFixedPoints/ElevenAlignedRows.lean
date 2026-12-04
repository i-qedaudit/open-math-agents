import ElevenFixedShape

/-! Align the two sorted digit rows with a common list of run lengths. -/
namespace ElevenAlignedRows
open LiftCore LiftBags OddCutRows

abbrev Run := ℕ × ℤ × ℤ

def blocks (runs : List Run) (f : ℤ → ℤ → ℤ) : Word :=
  runs.flatMap (fun r => List.replicate r.1 (f r.2.1 r.2.2))

def first (x _ : ℤ) := x
def second (_ y : ℤ) := y

theorem add_rows (runs : List Run) :
    List.zipWith (· + ·) (blocks runs first) (blocks runs second)=blocks runs (· + ·) := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨n,x,y⟩
    change List.zipWith (· + ·) (List.replicate n x++blocks rs first)
      (List.replicate n y++blocks rs second)=List.replicate n (x+y)++blocks rs (· + ·)
    rw [List.zipWith_append (by simp),ih]
    congr 1
    induction n with
    | zero => rfl
    | succ n hn => simp [List.replicate_succ,hn]

def word (a b d e : ℕ) : Word :=
  List.replicate a 1++List.replicate b 2++List.replicate d 3++List.replicate e 4

theorem sorted (a b d e : ℕ) : (word a b d e).Pairwise (· ≤ ·) := by
  simp [word,List.pairwise_append,List.mem_replicate]
  aesop

theorem asc_word (a b d e : ℕ) : asc (bag (word a b d e))=word a b d e :=
  ordered_repr (sorted a b d e) rfl

def large (c u : ℕ) : List Run :=
  [(c,1,0),(c,1,1),(c,2,1),(u,2,2),(c,3,2),(c,3,3),(c,4,3),(u,4,4),(c,5,4)]

def short (e d : ℕ) : List Run :=
  [(e+d,1,0),(e,1,1),(e+d,2,1),(e+d,3,2),(e,3,3),(e,4,3),(d,5,3),(e,5,4)]

private theorem join_tail (n q : ℕ) (j : ℤ) (r : Word) :
    List.replicate n j++(List.replicate q j++r)=List.replicate (n+q) j++r := by
  rw [←List.append_assoc,List.replicate_append_replicate]

theorem large_rows (c u : ℕ) :
    sums 5 (bag (word (2*c) (c+u) (2*c) (c+u))) c=blocks (large c u) (· + ·) := by
  rw [←add_rows,sums,low,lag,asc_word]
  congr 1 <;> simp [blocks,large,word,first,second,two_mul,List.append_assoc,join_tail,Nat.add_comm]

theorem short_rows (e d : ℕ) :
    sums 5 (bag (word (e+d+e) (e+d) (e+d+e) e)) (e+d)=blocks (short e d) (· + ·) := by
  rw [←add_rows,sums,low,lag,asc_word]
  congr 1 <;> simp [blocks,short,word,first,second,List.append_assoc,join_tail,Nat.add_comm]

end ElevenAlignedRows
