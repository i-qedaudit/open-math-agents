import CycleTiles

namespace CycleExceptions

open OMA.S_oeis_a401899 FibcycleWords FibcycleFiniteCertificate

def highFamily : List ℕ := [576, 932, 1508, 2440, 3948, 6388]

def within (n : ℕ) (v : State) : Bool :=
  if n ≤ 400 || highFamily.contains n then true else
    let g := common v
    decide (0 < g ∧ g ≤ 20000)

def rangeScan (n : ℕ) (v : State) (w : List ℕ) : Bool :=
  within n v && match w with
    | [] => true
    | c::cs => rangeScan (n+1) (advance v c) cs

theorem rangeScan_sound {n : ℕ} {v : State} {w : List ℕ} (h : rangeScan n v w = true)
    {i : ℕ} (hi : i ≤ w.length) : within (n+i) ((w.take i).foldl advance v) = true := by
  induction w generalizing n v i with
  | nil => have : i = 0 := by simpa using hi
           subst i; simpa [rangeScan] using h
  | cons c cs ih =>
    rw [rangeScan, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have key := ih h.2 (i:=i) (by simpa using hi)
      simpa only [List.take_succ_cons, List.foldl_cons, show n+(i+1) = n+1+i by omega] using key

def testWord := (fibStr 19).take 8000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem checked_range : rangeScan 0 start testWord = true := by decide +kernel

theorem range_score {n : ℕ} (hn : 400 < n) (hN : n ≤ 8000) (hx : n∉highFamily) :
    0 < FibcycleResidual.score (fibPrefix n).reverse ∧
      FibcycleResidual.score (fibPrefix n).reverse ≤ 20000 := by
  have hl : 8000 ≤ (fibStr 19).length := by rw [fibStr_len]; decide
  have hW : testWord.length = 8000 := List.length_take_of_le hl
  have hw := rangeScan_sound checked_range (i:=n) (hW ▸ hN)
  have q := read_prefix (List.take_prefix n (fibStr 19))
  rw [List.length_take_of_le (hN.trans hl)] at q
  have key : testWord.take n = fibPrefix n := by
    simpa [testWord, List.take_take, min_eq_left hN, fibPrefix] using q.symm
  rw [key, Nat.zero_add] at hw
  simpa [within, Nat.not_le.mpr hn, hx, FibcycleResidual.score_eq] using hw

end CycleExceptions
