import Mathlib

/-! Sound rational interval arithmetic with outward rounding to 224 binary places. -/

namespace RationalBox

structure Box where
  lo : ℚ
  hi : ℚ
deriving DecidableEq, Repr

def Contains (b : Box) (x : ℝ) := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def grid : ℚ := 2^224

def rounded (l u : ℚ) : Box :=
  ⟨(⌊l*grid⌋ : ℤ)/grid, (⌈u*grid⌉ : ℤ)/grid⟩

theorem rounded_spec {l u : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) :
    Contains (rounded l u) x := by
  have hg : 0 < grid := by norm_num [grid]
  have a : ((⌊l*grid⌋ : ℤ) : ℚ)/grid ≤ l := (div_le_iff₀ hg).mpr (Int.floor_le _)
  have b : u ≤ ((⌈u*grid⌉ : ℤ) : ℚ)/grid := (le_div_iff₀ hg).mpr (Int.le_ceil _)
  exact ⟨le_trans (Rat.cast_le.mpr a) hl, le_trans hu (Rat.cast_le.mpr b)⟩

def point (a : ℚ) : Box := ⟨a,a⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def minus (a b : Box) : Box := plus a (neg b)
def lower (a b c d : ℚ) := min (min a b) (min c d)
def upper (a b c d : ℚ) := max (max a b) (max c d)

def times (a b : Box) : Box :=
  rounded (lower (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi))
    (upper (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi))

def power (a : Box) : ℕ → Box
  | 0 => point 1
  | n+1 => times (power a n) a

def excludesZero (a : Box) : Bool := decide (0 < a.lo ∨ a.hi < 0)
def reciprocal (a : Box) : Box := rounded a.hi⁻¹ a.lo⁻¹

theorem point_spec (q : ℚ) : Contains (point q) (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem plus_spec {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (plus a b) (x+y) := by
  simpa [Contains, plus] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem neg_spec {a : Box} {x : ℝ} (hx : Contains a x) : Contains (neg a) (-x) := by
  simpa [Contains, neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem minus_spec {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (minus a b) (x-y) := by simpa [minus, sub_eq_add_neg] using plus_spec hx (neg_spec hy)

theorem segment {l u a b x v : ℝ} (ha : l ≤ v*a ∧ v*a ≤ u) (hb : l ≤ v*b ∧ v*b ≤ u)
    (hx : a ≤ x ∧ x ≤ b) : l ≤ v*x ∧ v*x ≤ u := by
  rcases le_total 0 v with hv | hv
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_left hx.1 hv),
      (mul_le_mul_of_nonneg_left hx.2 hv).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_left hx.2 hv),
      (mul_le_mul_of_nonpos_left hx.1 hv).trans ha.2⟩

theorem times_spec {a b : Box} {x y : ℝ} (hx : Contains a x) (hy : Contains b y) :
    Contains (times a b) (x*y) := by
  let l := lower (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)
  let u := upper (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)
  have h₁ : (l : ℝ) ≤ a.lo*(b.lo : ℝ) ∧ a.lo*(b.lo : ℝ) ≤ u := by
    simp [l,u,lower,upper]
  have h₂ : (l : ℝ) ≤ a.lo*(b.hi : ℝ) ∧ a.lo*(b.hi : ℝ) ≤ u := by
    simp [l,u,lower,upper]
  have h₃ : (l : ℝ) ≤ a.hi*(b.lo : ℝ) ∧ a.hi*(b.lo : ℝ) ≤ u := by
    simp [l,u,lower,upper]
  have h₄ : (l : ℝ) ≤ a.hi*(b.hi : ℝ) ∧ a.hi*(b.hi : ℝ) ≤ u := by
    simp [l,u,lower,upper]
  have hA := segment h₁ h₂ hy
  have hB := segment h₃ h₄ hy
  rw [mul_comm (a.lo : ℝ)] at hA
  rw [mul_comm (a.hi : ℝ)] at hB
  have h := segment hA hB hx
  exact rounded_spec (mul_comm y x ▸ h.1) (mul_comm y x ▸ h.2)

theorem power_spec {a : Box} {x : ℝ} (hx : Contains a x) (n : ℕ) :
    Contains (power a n) (x^n) := by
  induction n with
  | zero => simpa [power] using point_spec 1
  | succ n ih => simpa [power, pow_succ] using times_spec ih hx

theorem reciprocal_spec {a : Box} {x : ℝ} (hx : Contains a x)
    (ha : excludesZero a = true) : x ≠ 0 ∧ Contains (reciprocal a) x⁻¹ := by
  simp only [excludesZero, decide_eq_true_eq] at ha
  rcases ha with h | h
  · have hl : 0 < (a.lo : ℝ) := by exact_mod_cast h
    have hpos := hl.trans_le hx.1
    exact ⟨hpos.ne', rounded_spec (by simpa using inv_anti₀ hpos hx.2)
      (by simpa using inv_anti₀ hl hx.1)⟩
  · have hr : (a.hi : ℝ) < 0 := by exact_mod_cast h
    have hn := hx.2.trans_lt hr
    exact ⟨hn.ne, rounded_spec (by simpa using (inv_le_inv_of_neg hr hn).mpr hx.2)
      (by simpa using (inv_le_inv_of_neg hn (hx.1.trans_lt hn)).mpr hx.1)⟩

end RationalBox
