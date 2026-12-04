import GreenBounds

/-! Exact endpoint signs and 33-place coefficient enclosures for the two poles. -/

namespace PoleIntervals

open RationalBox GreenBounds

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def decimalCell (n digits : ℕ) : Box :=
  ⟨(n : ℚ)/10^digits,(n+1 : ℚ)/10^digits⟩

structure Site where
  s : Box
  mu : Box
  c : Box
  residue : Box

def first : Site :=
  ⟨decimalCell 55885061805860623021553361615878726970173871 44,
   decimalCell 2348237562773644152520130878257437 33,
   decimalCell 162428159393913312318624736481752 33,
   decimalCell 69170241532998763703540123101668 33⟩

def second : Site :=
  ⟨decimalCell 68215407558792298156180889047659126256687309 44,
   decimalCell 2148098553216584148628045466344931 33,
   decimalCell 29910861582238064025584502269424 33,
   decimalCell 13924343246472207831864148405626 33⟩

def signs (a : Site) : Bool :=
  let l := boxOuter (point a.s.lo)
  let r := boxOuter (point a.s.hi)
  l.regular && decide (0 < l.value.lo) && r.regular && decide (r.value.hi < 0)

def inside (x target : Box) : Bool := decide (target.lo < x.lo ∧ x.hi < target.hi)
def interior (b : Box) (x : ℝ) := (b.lo : ℝ) < x ∧ x < (b.hi : ℝ)

def parameters (a : Site) : Bool :=
  let v := boxOuter a.s
  let m := rate boxOps a.s
  let c := amp boxOps a.s v.slope
  let r := times c (reciprocal m)
  v.regular && decide (v.slope.hi < 0) && excludesZero a.s &&
    excludesZero (times a.s v.slope) && excludesZero m &&
    inside m a.mu && inside c a.c && inside r a.residue

theorem inside_spec {b c : Box} {x : ℝ} (hb : Contains b x) (hc : inside b c = true) :
    interior c x := by
  simp only [inside, decide_eq_true_eq] at hc
  exact ⟨(Rat.cast_lt.mpr hc.1).trans_le hb.1, hb.2.trans_lt (Rat.cast_lt.mpr hc.2)⟩

theorem signs_spec {a : Site} (h : signs a = true) (t dt : ℝ)
    (ht : Contains ⟨-16,16⟩ t) (hd : Contains ⟨-600,600⟩ dt) :
    (realOuter a.s.lo t dt).regular ∧ 0 < (realOuter a.s.lo t dt).value ∧
    (realOuter a.s.hi t dt).regular ∧ (realOuter a.s.hi t dt).value < 0 := by
  simp only [signs, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hp⟩, hr⟩, hn⟩ := h
  obtain ⟨hle, hv, _⟩ := real_outer_spec (point_spec _) ht hd hl
  obtain ⟨hre, hw, _⟩ := real_outer_spec (point_spec _) ht hd hr
  exact ⟨hle, lt_of_lt_of_le (by exact_mod_cast hp) hv.1,
    hre, lt_of_le_of_lt hw.2 (by exact_mod_cast hn)⟩

def AtSite (a : Site) (x t dt : ℝ) : Prop :=
  let v := realOuter x t dt
  let m := rate realOps x
  let c := amp realOps x v.slope
  v.regular ∧ v.slope < 0 ∧ interior a.mu m ∧ interior a.c c ∧ interior a.residue (c/m)

theorem parameters_spec {a : Site} {x t dt : ℝ} (h : parameters a = true)
    (hx : Contains a.s x) (ht : Contains ⟨-16,16⟩ t) (hd : Contains ⟨-600,600⟩ dt) :
    AtSite a x t dt := by
  simp only [parameters, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hv, hn⟩, hs⟩, hp⟩, hm⟩, hMu⟩, hC⟩, hR⟩ := h
  obtain ⟨hreg, _, hslope⟩ := real_outer_spec hx ht hd hv
  have m := rate_spec hx hs
  have c := amp_spec hx hslope hp
  exact ⟨hreg, lt_of_le_of_lt hslope.2 (by exact_mod_cast hn),
    inside_spec m hMu, inside_spec c hC,
    by simpa [div_eq_mul_inv] using inside_spec (times_spec c (reciprocal_spec m hm).2) hR⟩

theorem first_signs : signs first = true := by decide +kernel
theorem second_signs : signs second = true := by decide +kernel
theorem first_parameters : parameters first = true := by decide +kernel
theorem second_parameters : parameters second = true := by decide +kernel

end PoleIntervals
