import XorFlags

/-! The descending spans for a power of two consist of two reflected binary intervals. -/
namespace XorDyadic
open XorFlags Finset

def Closed (s : Finset ℕ) := ∀ x ∈ s, ∀ y ∈ s, x ^^^ y ∈ s

theorem closed_grow {s : Finset ℕ} (h : Closed s) (j : ℕ) : Closed (grow s j) := by
  intro x hx y hy
  rw [mem_grow] at hx hy ⊢
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact Or.inl (h x hx y hy)
  · exact Or.inr (by simpa only [Nat.xor_assoc] using h _ hx _ hy)
  · exact Or.inr (by simpa only [Nat.xor_assoc, Nat.xor_left_comm, Nat.xor_comm] using h _ hx _ hy)
  · exact Or.inl (by simpa only [Nat.xor_assoc, Nat.xor_left_comm, Nat.xor_comm, Nat.xor_xor_cancel_left] using h _ hx _ hy)

theorem closed_flag (k i : ℕ) : Closed (flag k i) := by
  induction i with
  | zero => simp [Closed, flag]
  | succ i ih => exact closed_grow ih _

theorem closed_range (m : ℕ) : Closed (range (2 ^ m)) :=
  fun _ hx _ hy => mem_range.mpr (Nat.xor_lt_two_pow (mem_range.mp hx) (mem_range.mp hy))

theorem generated {k i : ℕ} (hi : i ≤ k) (s : Finset ℕ) (zero : 0 ∈ s) (closed : Closed s)
    (labels : ∀ j, k - i ≤ j → j < k → j ∈ s) : flag k i ⊆ s := by
  induction i with
  | zero => simpa [flag] using zero
  | succ i ih =>
    have sub := ih (by omega) (fun j lo up => labels _ (by omega) up)
    intro x hx
    rcases (mem_grow _ _ _).mp hx with a|b
    · exact sub a
    · simpa only [cancel] using closed _ (sub b) _ (labels (k - (i + 1)) le_rfl (by omega))

theorem generated_label {k i j : ℕ} (lo : k - i ≤ j) (up : j < k) : j ∈ flag k i := by
  have take : k - j - 1 + 1 ≤ i := by omega
  apply increasing k take
  rw [flag, show k - (k - j - 1 + 1) = j by omega, mem_grow]
  exact Or.inr (by simpa using zero_flag k (k - j - 1))

theorem flag_bounded (m : ℕ) {i : ℕ} (le : i ≤ 2 ^ m) : flag (2 ^ m) i ⊆ range (2 ^ m) :=
  generated le _ (by simp) (closed_range m) (fun _ _ lt => mem_range.mpr lt)

theorem flag_full (m : ℕ) : flag (2 ^ m) (2 ^ m) = range (2 ^ m) := by
  apply Subset.antisymm (flag_bounded m le_rfl)
  exact fun j hj => generated_label (by omega) (mem_range.mp hj)

theorem reflect {x m : ℕ} (lo : x < 2 ^ m) : x ^^^ (2 ^ m - 1) = 2 ^ m - 1 - x := by
  have e := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat m x))
  simpa only [BitVec.toNat_xor, BitVec.toNat_not, BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lo] using e

theorem high_xor {x m : ℕ} (lo : x < 2 ^ m) : 2 ^ m ^^^ x = 2 ^ m + x := by
  have pos : 0 < 2 ^ m := by positivity
  have a := Nat.div_add_mod (2 ^ m ^^^ x) (2 ^ m)
  rw [Nat.xor_div_two_pow, Nat.div_self pos, Nat.div_eq_of_lt lo, Nat.xor_zero, mul_one, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.mod_eq_of_lt lo, Nat.zero_xor] at a
  exact a.symm

def band (m q : ℕ) := grow (range q) (2 ^ m - 1)

theorem band_iff {m q x : ℕ} : x ∈ band m q ↔ x < q ∨ x ^^^ (2 ^ m - 1) < q := by simp only [band, mem_grow, mem_range]

theorem flag_band {m i q : ℕ} (pi : 0 < i) (im : i ≤ 2 ^ m)
    (iq : i ≤ 2 ^ q) (tight : q = 0 ∨ 2 ^ (q - 1) < i) :
    flag (2 ^ m) i = band m (2 ^ q) := by
  let M := 2 ^ m
  let mask := M - 1
  have mp : 0 < M := by dsimp [M]; positivity
  have zero : 0 ∈ band m (2 ^ q) := band_iff.mpr (Or.inl (by positivity))
  have cl := closed_flag M i
  have maskIn : mask ∈ flag M i := generated_label (by dsimp [mask]; omega) (by dsimp [mask]; omega)
  have initial (a : ℕ) (h : a < i) : a ∈ flag M i := by
    have low : a < M := by omega
    have r := reflect low
    have z : a ^^^ mask ∈ flag M i := generated_label (by change M - i ≤ a ^^^ (2 ^ m - 1); rw [r]; dsimp [M] at * ; omega)
      (by change a ^^^ (2 ^ m - 1) < M; rw [r]; omega)
    simpa only [cancel] using cl _ z _ maskIn
  have small (a : ℕ) (h : a < 2 ^ q) : a ∈ flag M i := by
    rcases tight with qz|t
    · subst q
      apply initial
      norm_num at h
      omega
    · by_cases lo : a < 2 ^ (q - 1)
      · exact initial a (lo.trans t)
      · by_cases qz : q = 0
        · subst q
          exact initial _ (by norm_num at h; omega)
        have qb : 2 ^ q = 2 ^ (q - 1) + 2 ^ (q - 1) := by
          calc 2 ^ q = 2 ^ ((q - 1) + 1) := by congr 1; omega
               _ = _ := by rw [pow_succ]; omega
        have u : a - 2 ^ (q - 1) < 2 ^ (q - 1) := by omega
        have b := cl _ (initial _ t) _ (initial _ (u.trans t))
        rwa [high_xor u, show 2 ^ (q - 1) + (a - 2 ^ (q - 1)) = a by omega] at b
  apply Subset.antisymm
  · apply generated im _ zero (closed_grow (closed_range _) _)
    intro j lj uj
    apply band_iff.mpr
    right
    rw [reflect uj]
    omega
  · intro x hx
    rcases band_iff.mp hx with a|b
    · exact small _ a
    · simpa only [mask, M, cancel] using cl _ (small _ b) _ maskIn

end XorDyadic
