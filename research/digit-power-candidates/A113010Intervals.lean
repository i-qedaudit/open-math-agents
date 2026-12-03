import A113010Candidates

/-! Decimal prefixes and exact counts on arithmetic progressions, including endpoint equalities. -/

namespace A113010Candidates
open Finset

def HasPrefix (d s m p : ℕ) : Prop :=
  p*10^(d-m) ≤ d^s ∧ d^s < (p+1)*10^(d-m)

noncomputable def offset (m : ℕ) (p : ℕ) : ℝ := (m:ℝ)-Real.log p/Real.log 10

private theorem prefix_boundary (d m p : ℕ) (hm : m ≤ d) (hp : 0 < p) :
    Real.log ((p:ℝ)*10^(d-m)) = ((d:ℝ)-offset m p)*Real.log 10 := by
  have ten : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_sub hm]
  unfold offset
  field_simp
  ring

theorem prefix_strip {d s m p : ℕ} (hd : 10 ≤ d) (hm : m ≤ d) (hp : 0 < p) :
    HasPrefix d s m p ↔ phase d (offset m p) ≤ (s:ℝ) ∧ (s:ℝ) < phase d (offset m (p+1)) := by
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < d by omega) : 1 < (d:ℝ))
  unfold HasPrefix phase
  rw [div_le_iff₀ hlog,lt_div_iff₀ hlog]
  have lo : p*10^(d-m) ≤ d^s ↔ (p:ℝ)*10^(d-m) ≤ (d:ℝ)^s := by norm_cast
  have hi : d^s < (p+1)*10^(d-m) ↔ (d:ℝ)^s < (((p+1:ℕ):ℝ))*10^(d-m) := by norm_cast
  rw [lo,hi,← Real.log_le_log_iff (by positivity) (by positivity),
    ← Real.log_lt_log_iff (by positivity) (by positivity),
    prefix_boundary _ _ _ hm hp,prefix_boundary _ _ _ hm (by omega),Real.log_pow]

theorem prefix_width {d m p : ℕ} (hp : 0 < p) :
    phase d (offset m (p+1)) - phase d (offset m p) =
      Real.log (((p+1:ℕ):ℝ)/p) / Real.log d := by
  have hlog : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.log_div (by positivity) (by positivity)]
  unfold phase offset
  by_cases hd : Real.log (d:ℝ) = 0
  · simp [hd]
  · field_simp
    ring

noncomputable def indices (l u r t : ℝ) : Finset ℤ :=
  Ico ⌈(l-r)/t⌉ ⌈(u-r)/t⌉

theorem mem_indices {l u r t : ℝ} {k : ℤ} (ht : 0<t) :
    k ∈ indices l u r t ↔ l ≤ r+t*(k:ℝ) ∧ r+t*(k:ℝ)<u := by
  rw [indices,mem_Ico,Int.ceil_le,Int.lt_ceil,div_le_iff₀ ht,lt_div_iff₀ ht]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith

noncomputable def ceilingError (x : ℝ) : ℝ := (⌈x⌉:ℤ)-x

theorem indices_card {l u r t : ℝ} (h : l ≤ u) (ht : 0<t) :
    ((indices l u r t).card:ℝ) =
      (u-l)/t + ceilingError ((u-r)/t) - ceilingError ((l-r)/t) := by
  have ordered : ⌈(l-r)/t⌉ ≤ ⌈(u-r)/t⌉ :=
    Int.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub_right h _) ht.le)
  have zcard := Int.card_Ico_of_le _ _ ordered
  have casted : ((indices l u r t).card : ℝ) = (⌈(u-r)/t⌉:ℤ) - (⌈(l-r)/t⌉:ℤ) := by
    change (((Ico _ _).card:ℕ):ℝ) = _
    exact_mod_cast zcard
  rw [casted]
  unfold ceilingError
  ring

theorem ceilingError_bounds (x : ℝ) : 0 ≤ ceilingError x ∧ ceilingError x < 1 := by
  unfold ceilingError
  constructor
  · exact sub_nonneg.mpr (Int.le_ceil _)
  · linarith [Int.ceil_lt_add_one x]

end A113010Candidates
