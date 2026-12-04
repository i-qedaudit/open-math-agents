import DecimalCarry

namespace DecimalThree

open DecimalColumns DecimalCarry

def rep : ℕ → ℕ
  | 0 => 0
  | n+1 => 1+10*rep n

theorem nine_rep (n : ℕ) : 9*rep n+1=10^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [rep,pow_succ,← ih]; ring

theorem row_bound (f : Col → Bool) (w : List Col) : 9*row f w + 1 ≤ 10^w.length := by
  induction w with
  | nil => simp [row]
  | cons p w ih =>
    simp only [row,List.length_cons,pow_succ]
    cases f p <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem pure_eq {w : List Col} {p : Col} (hp : pure p w) : w = List.replicate w.length p := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    have hq := hp q List.mem_cons_self
    have hw := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
    simpa only [List.length_cons,List.replicate_succ,List.cons.injEq] using And.intro hq hw

theorem row_replicate (f : Col → Bool) (p : Col) (n : ℕ) :
    row f (List.replicate n p) = if f p then rep n else 0 := by
  induction n with
  | zero => cases f p <;> rfl
  | succ n ih => rw [List.replicate_succ,row,ih,rep]; cases f p <;> simp

def witness (h : ℕ) : ℕ := ((10^h)^2-9) * ((10^h+1)*rep h)

theorem candidate (t : ℕ) :
    value (10^(t+1)) (first :: List.replicate t rest) = witness (t+1) := by
  have he := nine_rep t
  have hB : 10 ≤ 10^(t+1) := by
    rw [pow_succ]
    have : 0 < 10^t := by positivity
    omega
  have h9 : 9 ≤ (10^(t+1))^2 := by nlinarith
  zify [value,witness,h9]
  simp [row,row_replicate,first,rest]
  simp only [rep,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  have ht : (10:ℤ)^t = 9*(rep t:ℤ)+1 := by exact_mod_cast he.symm
  rw [ht]; ring

theorem factor (t : ℕ) : (10^(t+1))^2-9 = (10^(t+1)-3)*(10^(t+1)+3) := by
  have hb : 10 ≤ 10^(t+1) := by
    rw [pow_succ]
    have : 0 < 10^t := by positivity
    omega
  have h9 : 9 ≤ (10^(t+1))^2 := by nlinarith
  zify [h9,show 3 ≤ 10^(t+1) by omega]
  ring

theorem fold_dvd (B : ℕ) (z : ℤ) (w : List Col) (hw : (B:ℤ)-z ∣ (value B w:ℤ)) :
    (B:ℤ)-z ∣ folded z w := by
  obtain ⟨k,hk⟩ := hw
  let b : ℤ := row Col.b w
  let c : ℤ := row Col.c w
  let d : ℤ := row Col.d w
  refine ⟨k-(b+((B:ℤ)+z)*c+((B:ℤ)^2+B*z+z^2)*d),?_⟩
  simp only [value,Nat.cast_add,Nat.cast_mul] at hk
  rw [folded_rows]
  dsimp only [b,c,d]
  linear_combination hk

theorem quotient_bounds (z q : ℤ) (hz : z=3 ∨ z= -3) (w : List Col)
    (hB : 10 ≤ (10:ℤ)^w.length)
    (he : folded z w = ((10:ℤ)^w.length-z)*q) :
    if z=3 then 0 ≤ q ∧ q ≤ 5 else -3 ≤ q ∧ q ≤ 1 := by
  have a := row_bound Col.a w
  have b := row_bound Col.b w
  have c := row_bound Col.c w
  have d := row_bound Col.d w
  zify at a b c d
  rw [folded_rows] at he
  have h0a : (0:ℤ) ≤ row Col.a w := by positivity
  have h0b : (0:ℤ) ≤ row Col.b w := by positivity
  have h0c : (0:ℤ) ≤ row Col.c w := by positivity
  have h0d : (0:ℤ) ≤ row Col.d w := by positivity
  rcases hz with rfl | rfl
  · simp only [if_true]
    constructor
    · by_contra! neg
      nlinarith [mul_nonneg (show (0:ℤ) ≤ 10^w.length-3 by omega) (show 0 ≤ -1-q by omega)]
    · by_contra! large
      nlinarith [mul_nonneg (show (0:ℤ) ≤ 10^w.length-3 by omega) (show 0 ≤ q-6 by omega)]
  · norm_num only [show (-3:ℤ)≠3 by decide,if_false]
    constructor
    · by_contra! neg
      nlinarith [mul_nonneg (show (0:ℤ) ≤ 10^w.length+3 by omega) (show 0 ≤ -4-q by omega)]
    · by_contra! large
      nlinarith [mul_nonneg (show (0:ℤ) ≤ 10^w.length+3 by omega) (show 0 ≤ q-2 by omega)]

theorem unique_word (w : List Col) (z : ℤ) (hz : z=3 ∨ z= -3)
    (hw : 0 < w.length) (hd : (10:ℤ)^w.length - z ∣ value (10^w.length) w) :
    value (10^w.length) w = 0 ∨ value (10^w.length) w = witness w.length := by
  obtain ⟨q,hq⟩ := fold_dvd (10^w.length) z w (by simpa using hd)
  push_cast at hq
  have hB : 10 ≤ (10:ℤ)^w.length := by
    obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.length ≠ 0)
    rw [he,pow_succ]
    have : (0:ℤ) < 10^k := by positivity
    omega
  have hs := initial hz (quotient_bounds z q hz w hB hq)
  have hin : z ∈ ([3,-3] : List ℤ) := by simpa using hz
  have read := decode z hin w ⟨q,z*q,.start⟩ hs (by dsimp; linear_combination hq)
  rcases read with hzero | ⟨v,rfl,hv⟩
  · left
    conv_lhs => arg 2; rw [pure_eq hzero]
    simp [value,row_replicate,zero]
  · right
    have hc := candidate v.length
    conv_lhs => arg 2; arg 2; rw [pure_eq hv]
    exact hc

end DecimalThree
