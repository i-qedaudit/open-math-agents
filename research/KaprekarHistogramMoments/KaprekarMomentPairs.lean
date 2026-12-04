import KaprekarMomentFormula

/-! Count actual pairs of numerical results with the same ordinary digit counts. -/
namespace KaprekarMomentPairs
open Finset KaprekarFiberWords KaprekarFiberIntegers KaprekarFiberTotals KaprekarFiberHistogram
open KaprekarHistograms KaprekarImageWords KaprekarImageCounts KaprekarMomentImages KaprekarMomentFormula

noncomputable def values {b : ℕ} (hb : 2≤b) (w : ℕ) :=
  (output_finite hb w).toFinset.image (number b)

theorem mem_values {b : ℕ} (hb : 2≤b) (w x : ℕ) : x∈values hb w ↔ x∈integerValues b w := by
  rw [values,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [Set.Finite.mem_toFinset] at hy
    exact ((positional_bijection hb w (look b false y)).mapsTo ⟨hy,rfl⟩).1
  · intro hx
    obtain ⟨y,hy,e⟩ := (positional_bijection hb w (encode b x)).surjOn ⟨hx,rfl⟩
    exact ⟨y,by rw [Set.Finite.mem_toFinset]; exact hy.1,e⟩

private noncomputable def group {b : ℕ} (hb : 2≤b) (w : ℕ) (h : Hist b) :=
  (values hb w).filter (fun x => encode b x=h)

private theorem group_card {b : ℕ} (hb : 2≤b) (w : ℕ) (h : Hist b) :
    (group hb w h).card=(fiber b false w h).ncard := by
  rw [(positional_bijection hb w h).ncard_eq]
  have same : (group hb w h : Set ℕ)=integerFiber b w h := by
    ext x
    simp only [Finset.mem_coe,group,mem_filter,mem_values,integerFiber,integerValues,Set.mem_ofPred_eq]
  rw [← same,Set.ncard_coe_finset]

noncomputable def agreeing {b : ℕ} (hb : 2≤b) (w : ℕ) (r : ℕ × ℕ → Prop) [DecidablePred r] :=
  ((values hb w) ×ˢ (values hb w)).filter (fun z => encode b z.1=encode b z.2 ∧ r z)

private theorem partition {b : ℕ} (hb : 2≤b) (w : ℕ) (r : ℕ × ℕ → Prop) [DecidablePred r] :
    (agreeing hb w r).card = ∑ h∈(image_finite hb false w).toFinset,
      (((group hb w h) ×ˢ (group hb w h)).filter r).card := by
  let zset := agreeing hb w r
  let hs := (image_finite hb false w).toFinset
  have covers : (zset : Set (ℕ × ℕ)).MapsTo (fun z => encode b z.1) hs := by
    intro z hz
    obtain ⟨inside,_⟩ := mem_filter.mp (show z∈agreeing hb w r from hz)
    obtain ⟨n,size,eq⟩ := (mem_values hb w z.1).mp (mem_product.mp inside).1
    change encode b z.1 ∈ (image_finite hb false w).toFinset
    rw [Set.Finite.mem_toFinset,← integer_image hb]
    exact ⟨n,size,congrArg (encode b) eq⟩
  have match_group (h : Hist b) : zset.filter (fun z => encode b z.1=h) =
      ((group hb w h) ×ˢ (group hb w h)).filter r := by
    ext z
    simp only [zset,agreeing,group,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨x,y⟩,e,rel⟩,hx⟩
      exact ⟨⟨⟨x,hx⟩,y,e.symm.trans hx⟩,rel⟩
    · rintro ⟨⟨⟨x,hx⟩,y,hy⟩,rel⟩
      exact ⟨⟨⟨x,y⟩,hx.trans hy.symm,rel⟩,hx⟩
  rw [Finset.card_eq_sum_card_fiberwise covers]
  apply sum_congr rfl; intro h _; rw [match_group]

theorem ordered_pairs {b : ℕ} (hb : 2≤b) (w : ℕ) :
    (agreeing hb w (fun _ => True)).card=formula b (w/2) 2 := by
  rw [partition,← exact_moment hb false,moment]
  simp [group_card,pow_two]

/-- Each unordered pair of distinct results is represented by its increasing ordering. -/
noncomputable def collisions {b : ℕ} (hb : 2≤b) (w : ℕ) :=
  (agreeing hb w (fun z => z.1<z.2)).card

private theorem choose_two (n : ℕ) : 2*n.choose 2+n=n^2 := by
  cases n with
  | zero => decide
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simp only [Nat.choose_one_right] at h
    nlinarith

theorem distinct_pairs {b : ℕ} (hb : 2≤b) (w : ℕ) :
    2*collisions hb w+(w/2+(b-1)).choose (b-1)=formula b (w/2) 2 := by
  rw [collisions,partition,← KaprekarFiberTotals.sum_fibers hb false,
    ← exact_moment hb false,moment,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rw [Finset.card_product_filter_lt,group_card]
  exact choose_two _

end KaprekarMomentPairs
