import RepeatedCutPairs

/-! The number of cumulative ties after repeating blocks of digit labels. -/
namespace RepeatedCutCard
open KaprekarCutPairs RepeatedCutPairs

private theorem unpack {B p q a b : ℕ} (ha : a<B) (hb : b<B) (eq : p*B+a=q*B+b) : p=q ∧ a=b := by
  obtain ⟨pd,pm⟩ := coordinates p ha
  obtain ⟨qd,qm⟩ := coordinates q hb
  rw [eq,qd] at pd
  rw [eq,qm] at pm
  exact ⟨pd.symm,pm.symm⟩

theorem boundaries_card {B : ℕ} (hb : 0<B) (t : ℕ) : (boundaries B t).card=t/2 := by
  unfold boundaries
  rw [Finset.card_image_of_injOn,Nat.card_Icc]
  · omega
  · intro p _ q _ eq
    have first := congrArg Prod.fst eq
    exact (unpack (a:=0) (b:=0) hb hb (by simpa only [Nat.add_zero] using first)).1

theorem across_card (B M t : ℕ) (f : ℕ → ℕ) :
    (across B M t f).card=t/2*(orderedPairs B M f).card := by
  unfold across
  rw [Finset.card_image_of_injOn,Finset.card_product,Finset.card_range]
  rintro ⟨p,a,b⟩ hp ⟨q,c,d⟩ hq eq
  have hab := mem_ordered.mp (Finset.mem_product.mp hp).2
  have hcd := mem_ordered.mp (Finset.mem_product.mp hq).2
  have fs : p*B+a=q*B+c := congrArg Prod.fst eq
  have sn : (t-1-p)*B+b=(t-1-q)*B+d := congrArg Prod.snd eq
  obtain ⟨rfl,rfl⟩ := unpack hab.1 hcd.1 fs
  have same : b=d := Nat.add_left_cancel sn
  rw [same]

theorem central_card (B M t : ℕ) (f : ℕ → ℕ) :
    (central B M t f).card=if t%2=1 then (pairs B M f).card else 0 := by
  unfold central
  split_ifs
  · apply Finset.card_image_of_injOn
    rintro ⟨a,b⟩ _ ⟨c,d⟩ _ eq
    have fs : t/2*B+a=t/2*B+c := congrArg Prod.fst eq
    have sn : t/2*B+b=t/2*B+d := congrArg Prod.snd eq
    rw [Nat.add_left_cancel fs,Nat.add_left_cancel sn]
  · rfl

private theorem boundary_residue {B t i j : ℕ} (h : (i,j)∈boundaries B t) : i%B=0 := by
  obtain ⟨p,_,eq⟩ := Finset.mem_image.mp h
  have fs : p*B=i := congrArg Prod.fst eq
  rw [←fs,Nat.mul_mod_left]

private theorem across_position {B M t i j : ℕ} {f : ℕ → ℕ} (bd : PrefixBounds B M f)
    (h : (i,j)∈across B M t f) : i/B<t/2 ∧ 0 < i%B := by
  obtain ⟨⟨p,a,b⟩,mem,eq⟩ := Finset.mem_image.mp h
  obtain ⟨left,hit⟩ := Finset.mem_product.mp mem
  have ha := (mem_ordered.mp hit).1
  have fs : p*B+a=i := congrArg Prod.fst eq
  rw [←fs,(coordinates p ha).1,(coordinates p ha).2]
  exact ⟨Finset.mem_range.mp left,(both_pos bd hit).1⟩

private theorem central_position {B M t i j : ℕ} {f : ℕ → ℕ} (bd : PrefixBounds B M f)
    (h : (i,j)∈central B M t f) : i/B=t/2 ∧ 0 < i%B := by
  by_cases odd : t%2=1
  · rw [central,if_pos odd] at h
    obtain ⟨⟨a,b⟩,mem,eq⟩ := Finset.mem_image.mp h
    have hit : (a,b)∈orderedPairs B M f := (Finset.mem_filter.mp mem).1
    have ha := (mem_ordered.mp hit).1
    have fs : t/2*B+a=i := congrArg Prod.fst eq
    rw [←fs,(coordinates (t/2) ha).1,(coordinates (t/2) ha).2]
    exact ⟨rfl,(both_pos bd hit).1⟩
  · simp [central,odd] at h

theorem count {B M : ℕ} {f : ℕ → ℕ} (hb : 0<B) (bd : PrefixBounds B M f) (t : ℕ) :
    (pairs (t*B) (t*M) (repeated B M f)).card=t/2+t/2*(orderedPairs B M f).card+
      (if t%2=1 then (pairs B M f).card else 0) := by
  have sep : Disjoint (boundaries B t) (across B M t f) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ full part
    have zero := boundary_residue full
    have pos := (across_position bd part).2
    omega
  have mid : Disjoint (boundaries B t ∪ across B M t f) (central B M t f) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ either mid
    obtain ⟨half,pos⟩ := central_position bd mid
    obtain full|part := Finset.mem_union.mp either
    · have z := boundary_residue full
      omega
    · have lt := (across_position bd part).1
      omega
  rw [all_pairs hb bd,Finset.card_union_of_disjoint mid,Finset.card_union_of_disjoint sep,
    boundaries_card hb,across_card,central_card]

/-- The diagonal correction includes a cut separating two equal halves of an original block. -/
theorem count_formula {B M : ℕ} {f : ℕ → ℕ} (hb : 0<B) (bd : PrefixBounds B M f) (t : ℕ) :
    (pairs (t*B) (t*M) (repeated B M f)).card+t/2*(diagonals B M f).card=t*(pairs B M f).card+t/2 := by
  rw [count hb bd]
  let a := (orderedPairs B M f).card
  let d := (pairs B M f).card
  let e := (diagonals B M f).card
  have double : a+e=2*d := ordered_card B M f
  change t/2+t/2*a+(if t%2=1 then d else 0)+t/2*e=t*d+t/2
  by_cases odd : t%2=1
  · rw [if_pos odd]
    have ht : t/2*2+1=t := by omega
    calc _ = t/2*(a+e)+d+t/2 := by ring
         _ = (t/2*2+1)*d+t/2 := by rw [double]; ring
         _ = _ := by rw [ht]
  · rw [if_neg odd]
    have ht : t/2*2=t := by omega
    calc _ = t/2*(a+e)+t/2 := by ring
         _ = (t/2*2)*d+t/2 := by rw [double]; ring
         _ = _ := by rw [ht]

theorem clean_blocks {B M : ℕ} {f : ℕ → ℕ} (hb : 0<B) (bd : PrefixBounds B M f)
    (clean : pairs B M f=∅) (t : ℕ) :
    pairs (t*B) (t*M) (repeated B M f)=boundaries B t := by
  have card := ordered_card B M f
  rw [clean,Finset.card_empty,Nat.mul_zero] at card
  have no : orderedPairs B M f=∅ := Finset.card_eq_zero.mp (by omega)
  rw [all_pairs hb bd]
  simp [across,central,clean,no]

end RepeatedCutCard
