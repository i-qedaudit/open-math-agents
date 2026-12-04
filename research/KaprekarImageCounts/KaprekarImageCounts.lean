import KaprekarImageUniqueness
import KaprekarSlotCounts

/-! Count the actual image in both conventions by endpoint pairs and bounded multisets. -/
namespace KaprekarImageCounts
open KaprekarHistograms KaprekarImageWords KaprekarImageCodes KaprekarImageUniqueness KaprekarSlotCounts

private abbrev Family := Σ _ : ℕ × ℕ, Multiset ℕ

private def pack : (Unit ⊕ (ℕ ⊕ Family)) ≃ Code where
  toFun
    | .inl _ => .flat
    | .inr (.inl j) => .one j
    | .inr (.inr ⟨(a,d),ps⟩) => .many a d ps
  invFun
    | .flat => .inl ()
    | .one j => .inr (.inl j)
    | .many a d ps => .inr (.inr ⟨(a,d),ps⟩)
  left_inv x := by rcases x with ⟨⟩|j|⟨⟨a,d⟩,ps⟩ <;> rfl
  right_inv x := by cases x <;> rfl

private def singles (b w : ℕ) := if 2≤w then Finset.range (rank b) else ∅
private def pairs (b w : ℕ) : Finset (ℕ × ℕ) :=
  if 4≤w then Finset.Icc 1 (half b) ×ˢ Finset.Icc 1 (half b) else ∅
private def families (b w : ℕ) : Finset Family :=
  (pairs b w).sigma (fun t => choices (lower t.1 t.2) (rank b-lower t.1 t.2) (w/2-2))
private def codes (b w : ℕ) : Finset Code :=
  (({()} : Finset Unit).disjSum ((singles b w).disjSum (families b w))).map pack.toEmbedding

private theorem mem_codes (b w : ℕ) (c : Code) : c∈codes b w ↔ admissible b w c := by
  rw [codes, Finset.mem_map_equiv]
  cases c with
  | flat => simp [pack,admissible]
  | one j =>
    simp only [pack,Equiv.coe_fn_symm_mk,Finset.inr_mem_disjSum,Finset.inl_mem_disjSum,admissible,singles]
    split <;> simp_all
  | many a d ps =>
    simp only [pack,Equiv.coe_fn_symm_mk,Finset.inr_mem_disjSum,families,Finset.mem_sigma,
      pairs,mem_choices,admissible]
    by_cases wide : 4≤w
    · simp only [if_pos wide,Finset.mem_product,Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨pa,ah⟩,pd,dh⟩,bound,cap⟩
        have lr : lower a d≤rank b := by unfold lower half rank at *; omega
        exact ⟨pa,ah,pd,dh,fun j hj => by have h := bound j hj; omega,by omega⟩
      · rintro ⟨pa,ah,pd,dh,bound,cap⟩
        have lr : lower a d≤rank b := by unfold lower half rank at *; omega
        exact ⟨⟨⟨pa,ah⟩,pd,dh⟩,fun j hj => by have h := bound j hj; omega,by omega⟩
    · simp only [if_neg wide,Finset.notMem_empty,false_and,false_iff,not_and]
      omega

/-- The number of output histograms, parametrized by the integer half-width. -/
def total (b m : ℕ) :=
  1 + (if 1≤ m then rank b else 0) + if 2≤ m then
    ∑ a ∈ Finset.Icc 1 (half b), ∑ d ∈ Finset.Icc 1 (half b),
      (m-2+(rank b-lower a d)).choose (rank b-lower a d)
    else 0

private theorem card_codes (b w : ℕ) : (codes b w).card=total b (w/2) := by
  simp only [codes,Finset.card_map,Finset.card_disjSum,Finset.card_singleton,families,Finset.card_sigma,card_choices]
  by_cases wide : 4≤w
  · have one : 2≤w := by omega
    have pa : 1≤w/2 := by omega
    have pb : 2≤w/2 := by omega
    simp [total,pairs,singles,wide,one,pa,pb,Finset.sum_product,Nat.add_assoc]
  · have pb : ¬2≤w/2 := by omega
    by_cases one : 2≤w
    · have pa : 1≤w/2 := by omega
      simp [total,pairs,singles,wide,one,pa,pb]
    · have pa : ¬1≤w/2 := by omega
      simp [total,pairs,singles,wide,one,pa,pb]

private theorem image_eq {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) :
    wordImage b pad w = value b pad w '' (codes b w : Set Code) := by
  ext y
  rw [canonical hb]
  exact exists_congr fun c => and_congr_left fun _ => (mem_codes b w c).symm

theorem image_finite {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) :
    (wordImage b pad w).Finite := by
  rw [image_eq hb]
  exact (codes b w).finite_toSet.image _

theorem count_words {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) :
    (wordImage b pad w).ncard=total b (w/2) := by
  rw [image_eq hb]
  have inj : Set.InjOn (value b pad w) (codes b w) :=
    (injective hb pad).mono (fun c hc => (mem_codes b w c).mp hc)
  rw [inj.ncard_image,Set.ncard_coe_finset,card_codes]

theorem count_integers {b : ℕ} (hb : 2≤b) (w : ℕ) :
    (integerImage b w).ncard=total b (w/2) := by
  rw [integer_image hb,count_words hb]

theorem equal_conventions {b : ℕ} (hb : 2≤b) (w : ℕ) :
    (integerImage b w).ncard=(wordImage b true w).ncard := by
  rw [count_integers hb,count_words hb]

theorem adjacent_widths {b : ℕ} (hb : 2≤b) (pad : Bool) (m : ℕ) :
    (wordImage b pad (2*m)).ncard=(wordImage b pad (2*m+1)).ncard := by
  rw [count_words hb,count_words hb,show (2*m+1)/2=(2*m)/2 by omega]

end KaprekarImageCounts
