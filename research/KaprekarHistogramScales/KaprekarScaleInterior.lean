import KaprekarScaleFamilies

/-! A full-density set of occupancy vectors on which both endpoint corrections vanish. -/
namespace KaprekarScaleInterior
open Finset KaprekarImageCodes KaprekarSlotCounts KaprekarScaleFamilies KaprekarScaleGeometry
open KaprekarFiberEndpoints KaprekarFiberFactors KaprekarFiberSizes

def fill (r : ℕ) : ℕ → Multiset ℕ
  | 0 => 0
  | t+1 => fill r t+(range r).val

theorem fill_card (r t : ℕ) : (fill r t).card=r*t := by
  induction t with
  | zero => simp [fill]
  | succ t ih => simp [fill,ih,Nat.mul_succ]

theorem fill_count {r j : ℕ} (hj : j<r) (t : ℕ) : (fill r t).count j=t := by
  have c : (range r).val.count j=1 := Multiset.count_eq_one_of_mem (range r).nodup (mem_range.mpr hj)
  induction t with
  | zero => simp [fill]
  | succ t ih => simp only [fill,Multiset.count_add,ih,c]

theorem fill_mem {r t j : ℕ} (mem : j∈fill r t) : j<r := by
  induction t with
  | zero => simp [fill] at mem
  | succ t ih => rcases Multiset.mem_add.mp mem with old|fresh; exact ih old; exact mem_range.mp fresh

def translated (r n t : ℕ) := (choices 0 r (n-r*t)).image (fun p => p+fill r t)

theorem translated_card (r n t : ℕ) : (translated r n t).card=(n-r*t+r).choose r := by
  rw [translated,card_image_of_injective _ (fun _ _ e => add_right_cancel e),card_choices]

theorem translated_subset {r n t : ℕ} (cap : r*t≤n) : translated r n t⊆choices 0 r n := by
  intro p mem
  obtain ⟨q,hq,rfl⟩ := mem_image.mp mem
  obtain ⟨rng,bd⟩ := (mem_choices ..).mp hq
  apply (mem_choices ..).mpr
  refine ⟨?_,by rw [Multiset.card_add,fill_card]; omega⟩
  intro j h
  rcases Multiset.mem_add.mp h with old|fresh
  · exact rng j old
  · exact ⟨Nat.zero_le _,by simpa using fill_mem fresh⟩

theorem translated_count {r n t j : ℕ} (hj : j<r) {p : Multiset ℕ} (mem : p∈translated r n t) :
    t≤p.count j := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp mem
  rw [Multiset.count_add,fill_count hj]; omega

theorem plain_weight {b d : ℕ} (hb : 2≤b) (pd : 1≤d) (dh : d≤half b) {p : Multiset ℕ}
    (range_p : ∀ j∈p,j<rank b) (full : ∀ j<rank b,j∈p) :
    weight b (.many 1 d p)=∏ j∈Icc d (KaprekarFiberFactors.interior b),(p.count j+1) := by
  have zero : 0∈p := full 0 (by unfold rank; omega)
  have lo : lowExtra b 1 d p=0 := by
    rw [lowExtra,if_neg]
    rintro ⟨_,_,sup⟩
    have h := (mem_Icc.mp (sup (Multiset.mem_toFinset.mpr zero))).1
    omega
  have hi : highExtra b 1 d p=0 := by
    rw [highExtra,if_neg]
    rintro ⟨less,_,sup⟩
    have rd : d<rank b := by unfold rank; omega
    have h := (mem_Icc.mp (sup (Multiset.mem_toFinset.mpr (full d rd)))).2
    omega
  rw [many_weight le_rfl (pd.trans dh) pd dh (fun j h => ⟨by simp [lower],range_p j h⟩),lo,hi]
  simp [product]

theorem bounds {b d n t : ℕ} (hb : 2≤b) (pd : 1≤d) (dh : d≤half b) (positive : 1≤t)
    (cap : rank b*t≤n) {p : Multiset ℕ} (mem : p∈translated (rank b) n t) :
    (t+1)^KaprekarScaleGeometry.exponent b d≤weight b (.many 1 d p) ∧
      weight b (.many 1 d p)≤(n+1)^KaprekarScaleGeometry.exponent b d := by
  obtain ⟨rng,bd⟩ := (mem_choices ..).mp (translated_subset cap mem)
  have all (j : ℕ) (hj : j<rank b) : j∈p :=
    Multiset.count_pos.mp (by have := translated_count hj mem; omega)
  have cd : (Icc d (KaprekarFiberFactors.interior b)).card=KaprekarScaleGeometry.exponent b d := by
    rw [Nat.card_Icc]; unfold KaprekarFiberFactors.interior KaprekarScaleGeometry.exponent half at *; omega
  rw [plain_weight hb pd dh (fun j h => by simpa using (rng j h).2) all,← cd]
  constructor
  · rw [← Finset.prod_const]
    apply Finset.prod_le_prod' (fun j hj => ?_)
    have i := (mem_Icc.mp hj).2
    have reach : j<rank b := by unfold KaprekarFiberFactors.interior half rank at *; omega
    have := translated_count reach mem
    omega
  · rw [← Finset.prod_const]
    apply Finset.prod_le_prod' (fun j _ => ?_)
    have := Multiset.count_le_card j p; omega

end KaprekarScaleInterior
