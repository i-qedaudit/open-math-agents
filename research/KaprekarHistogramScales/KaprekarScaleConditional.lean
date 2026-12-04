import KaprekarScalePowers
import KaprekarScaleApproximation

/-! The conditional distribution at every power cutoff, including integer exponents. -/
namespace KaprekarScaleConditional
open Finset Filter KaprekarHistograms KaprekarImageCodes KaprekarSlotCounts KaprekarFiberHistogram
open KaprekarFiberSizes KaprekarScaleFamilies KaprekarScaleInterior
open scoped Topology

def event (b : ℕ) (pad : Bool) (w p q : ℕ) (h : Hist b) : Prop :=
  (fiber b pad w h).ncard ^ q ≤ (w / 2) ^ p

noncomputable def passed (b : ℕ) (pad : Bool) (w p q : ℕ) (s : Finset (Hist b)) : Finset (Hist b) := by
  classical exact s.filter (event b pad w p q)

noncomputable def conditional (b : ℕ) (pad : Bool) (w d p q : ℕ) : ℚ :=
  let s := histograms b pad w d
  ((passed b pad w p q s).card : ℚ) / s.card

def answer (b d p q : ℕ) : ℚ := if KaprekarScaleGeometry.exponent b d*q ≤ p then 1 else 0

theorem approximate {b w m L d p q : ℕ} (hb : 2 ≤ b) (pad : Bool) (hw : w/2 = m)
    (pd : 1 ≤ d) (dh : d ≤ half b) (large : 2*rank b ≤ L) (wide : 4 ≤ m) (ready : L ≤ m)
    (power : L ^ (KaprekarScaleGeometry.exponent b d * q) < m) :
    |conditional b pad w d p q - answer b d p q| ≤ 2*(rank b:ℚ)^2/L := by
  classical
  let r := rank b
  let t := m/L
  let n := m-2
  let s := histograms b pad w d
  let f := fun x => value b pad w (.many 1 d x)
  let inner := translated r n t
  have hr : 0 < r := by dsimp [r,rank]; omega
  have hL : 0 < L := by change 2*r ≤ L at large; omega
  have ht : 1 ≤ t := Nat.div_pos ready hL
  have fit : r*t ≤ n := KaprekarScaleApproximation.room large wide
  have enough : 2 ≤ w/2 := by omega
  have sub : inner ⊆ boxes b w := by
    simpa only [boxes,hw] using translated_subset fit
  have inside : inner.image f ⊆ s := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_layer.mpr ⟨enough,pd,dh,x,sub hx,rfl⟩
  have full : s.card = (n+r).choose r := by
    simpa only [s,n,r,hw] using KaprekarScaleFamilies.card hb pad enough pd dh
  have interiorCard : (inner.image f).card = (n-r*t+r).choose r := by
    rw [card_image_of_injOn ((injOn_boxes hb pad enough pd dh).mono (show (↑inner:Set (Multiset ℕ)) ⊆ ↑(boxes b w) from sub))]
    exact translated_card ..
  have pos : 0 < s.card := by rw [full]; exact Nat.choose_pos (by omega)
  have eq (y) (hy : y∈inner.image f) :
      event b pad w p q y ↔ KaprekarScaleGeometry.exponent b d*q ≤ p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨lo,hi⟩ := bounds hb pd dh ht fit hx
    rw [event,hw,show f x = value b pad w (.many 1 d x) from rfl,count_fiber hb pad (valid enough pd dh (sub hx))]
    exact KaprekarScalePowers.cutoff hL power lo (hi.trans (Nat.pow_le_pow_left (by dsimp [n]; omega) _))
  have a := KaprekarScaleApproximation.count_error s (inner.image f) (event b pad w p q)
    (KaprekarScaleGeometry.exponent b d*q ≤ p) inside pos eq
  change |conditional b pad w d p q - answer b d p q| ≤ _ at a
  rw [full,interiorCard] at a
  exact a.trans (KaprekarScaleApproximation.loss hr large wide)

theorem cutoff {b d e : ℕ} (hb : 2 ≤ b) (pad : Bool) (he : e ≤ 1) (pd : 1 ≤ d)
    (dh : d ≤ half b) (p q : ℕ) :
    Tendsto (fun m : ℕ => conditional b pad (2*m+e) d p q) atTop (𝓝 (answer b d p q)) := by
  apply KaprekarScaleApproximation.squeeze (C:=2*(rank b:ℚ)^2) (start:=2*rank b)
  intro L hL
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop L,
    eventually_gt_atTop (L ^ (KaprekarScaleGeometry.exponent b d*q))] with m hm ready power
  exact approximate hb pad (by omega) pd dh hL hm ready power

end KaprekarScaleConditional
