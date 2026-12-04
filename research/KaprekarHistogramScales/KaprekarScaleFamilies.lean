import KaprekarScaleLeading

/-! Actual histogram classes carrying each dominant gap label. -/
namespace KaprekarScaleFamilies
open Finset Filter KaprekarImageCodes KaprekarImageWords KaprekarHistograms KaprekarImageUniqueness
open KaprekarFiberHistogram KaprekarFiberSizes KaprekarSlotCounts KaprekarMomentImages
open KaprekarImageCounts KaprekarMomentFormula KaprekarScaleGeometry KaprekarScaleLeading
open scoped Topology

def boxes (b w : ℕ) := choices 0 (rank b) (w/2-2)
noncomputable def histograms (b : ℕ) (pad : Bool) (w d : ℕ) : Finset (Hist b) := by
  classical
  exact if 2≤w/2 ∧ 1≤d ∧ d≤half b then
    (boxes b w).image (fun p => value b pad w (.many 1 d p)) else ∅

theorem valid {b w d : ℕ} (hw : 2≤w/2) (pd : 1≤d) (dh : d≤half b)
    {p : Multiset ℕ} (hp : p∈boxes b w) : admissible b w (.many 1 d p) := by
  obtain ⟨bounds,cap⟩ := (mem_choices ..).mp hp
  exact ⟨le_rfl,pd.trans dh,pd,dh,by simpa [lower] using bounds,by omega⟩

theorem mem_layer {b w d : ℕ} {pad : Bool} {h : Hist b} :
    h∈histograms b pad w d ↔ 2≤w/2 ∧ 1≤d ∧ d≤half b ∧
      ∃ p∈boxes b w,value b pad w (.many 1 d p)=h := by
  classical
  by_cases ok : 2≤w/2 ∧ 1≤d ∧ d≤half b
  · simp [histograms,ok]
  · simp [histograms,ok]; tauto

theorem contained {b : ℕ} (hb : 2≤b) (pad : Bool) (w d : ℕ) :
    (histograms b pad w d:Set (Hist b))⊆wordImage b pad w := by
  intro h hp
  obtain ⟨hw,pd,dh,p,mem,rfl⟩ := mem_layer.mp hp
  exact (canonical hb pad w _).mpr ⟨_,valid hw pd dh mem,rfl⟩

theorem separate {b d j : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) (ne : d≠j) :
    Disjoint (histograms b pad w d) (histograms b pad w j) := by
  apply Finset.disjoint_left.mpr
  intro h hd hj
  obtain ⟨hw,pd,dh,p,hp,rfl⟩ := mem_layer.mp hd
  obtain ⟨hw',pj,jh,q,hq,eq⟩ := mem_layer.mp hj
  have e := injective hb pad (valid hw' pj jh hq) (valid hw pd dh hp) eq
  exact ne (Code.many.inj e).2.1.symm

theorem injOn_boxes {b w d : ℕ} (hb : 2≤b) (pad : Bool) (hw : 2≤w/2)
    (pd : 1≤d) (dh : d≤half b) :
    Set.InjOn (fun p => value b pad w (.many 1 d p)) (boxes b w) :=
  fun _ hp _ hq e => (Code.many.inj (injective hb pad (valid hw pd dh hp) (valid hw pd dh hq) e)).2.2

theorem card {b w d : ℕ} (hb : 2≤b) (pad : Bool) (hw : 2≤w/2) (pd : 1≤d) (dh : d≤half b) :
    (histograms b pad w d).card=(w/2-2+rank b).choose (rank b) := by
  rw [histograms,if_pos ⟨hw,pd,dh⟩,Finset.card_image_of_injOn (injOn_boxes hb pad hw pd dh),boxes,card_choices]

noncomputable def powerSum (b : ℕ) (pad : Bool) (w d k : ℕ) :=
  ∑ y∈histograms b pad w d,(fiber b pad w y).ncard^k

theorem power_eq {b w d : ℕ} (hb : 2≤b) (pad : Bool) (hw : 2≤w/2) (pd : 1≤d) (dh : d≤half b) (k : ℕ) :
    powerSum b pad w d k=pairSum b (w/2) k 1 d := by
  classical
  rw [powerSum,histograms,if_pos ⟨hw,pd,dh⟩,Finset.sum_image (injOn_boxes hb pad hw pd dh)]
  simp only [pairSum,lower,Nat.sub_self,Nat.zero_min,Nat.sub_zero,boxes]
  apply sum_congr rfl; intro p hp
  rw [count_fiber hb pad (valid hw pd dh hp)]

theorem mass_limit {b d e : ℕ} (hb : 2≤b) (pad : Bool) (he : e≤1) (pd : 1≤d) (dh : d≤half b) :
    Tendsto (fun m : ℕ => ((histograms b pad (2*m+e) d).card:ℚ)/((wordImage b pad (2*m+e)).ncard:ℚ))
      atTop (𝓝 (1/(half b:ℚ))) := by
  have hp : 0<half b := by unfold half; omega
  have lim := (power_limit hb pd dh 0).div (KaprekarMomentLimits.histogram_limit hb) (by positivity)
  have val : layerLead b d 0/((half b:ℚ)/(rank b).factorial)=1/(half b:ℚ) := by
    simp [layerLead,layerDegree]; field_simp
  rw [← val]
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hw : (2*m+e)/2=m := by omega
  have top : (histograms b pad (2*m+e) d).card=pairSum b m 0 1 d := by
    simpa [powerSum,hw] using power_eq hb pad (show 2≤(2*m+e)/2 by omega) pd dh 0
  have bot : (wordImage b pad (2*m+e)).ncard=formula b m 0 := by
    rw [Set.ncard_eq_toFinset_card _ (image_finite hb pad _)]
    simpa [moment,hw] using exact_moment hb pad (2*m+e) 0
  have nz : (m:ℚ)≠0 := by positivity
  rw [top,bot]
  simp [Pi.div_apply,layerDegree,div_div_div_cancel_right₀,nz]

end KaprekarScaleFamilies
