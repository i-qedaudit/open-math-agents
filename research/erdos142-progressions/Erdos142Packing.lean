import Erdos142ColorArgument

/-! # Disjoint monochromatic arithmetic progressions and the size of the remainder -/

namespace ProgressionRecognition
open Filter OAI.Erdos3
open scoped Topology

def Block {q : ℕ} (k : ℕ) (color : ℕ → Fin q) (B : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ B = (Finset.range k).image (fun i => a+i*d) ∧
    ∀ n∈B, color n = color a

def Packing {q : ℕ} (k : ℕ) (color : ℕ → Fin q) (S : Finset ℕ)
    (F : Finset (Finset ℕ)) : Prop :=
  (∀ B ∈ F, B ⊆ S ∧ Block k color B) ∧
  ∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C

theorem block_card {q k : ℕ} {color : ℕ → Fin q} {B : Finset ℕ} (h : Block k color B) :
    B.card = k := by
  obtain ⟨a,d,hd,rfl,_⟩ := h
  rw [Finset.card_image_of_injective,Finset.card_range]
  intro i j eq
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel eq)

theorem pack_bounded_remainder {k N q : ℕ} (hk : 0 < k) (color : ℕ → Fin q)
    (S : Finset ℕ) (sub : S ⊆ Finset.Icc 1 N) :
    ∃ F : Finset (Finset ℕ), Packing k color S F ∧
      (S \ F.biUnion id).card ≤ q * extremalNumber k N := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ q * extremalNumber k N
    · refine ⟨∅,by simp [Packing],?_⟩
      simpa using small
    have large : (Finset.univ : Finset (Fin q)).card * extremalNumber k N < S.card := by
      simpa using (lt_of_not_ge small)
    obtain ⟨t,_,ht⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f:=color) (fun n (_ : n∈S) => Finset.mem_univ (color n)) large
    obtain ⟨a,d,hd,ha⟩ := hasAP_of_extremalNumber_lt_card
      ((Finset.filter_subset _ _).trans sub) ht
    let B := (Finset.range k).image (fun i => a+i*d)
    have mem (i) (hi : i<k) : a+i*d∈S ∧ color (a+i*d)=t :=
      Finset.mem_filter.mp (ha i hi)
    have col : color a = t := by simpa using (mem 0 hk).2
    have inB (n) (hn : n∈B) : n∈S ∧ color n=t := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
      exact mem i (Finset.mem_range.mp hi)
    have Bsub : B ⊆ S := fun n hn => (inB n hn).1
    have good : Block k color B := ⟨a,d,hd,rfl,fun n hn => (inB n hn).2.trans col.symm⟩
    have first : a∈B := Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hk,by simp⟩
    let T := S \ B
    have strict : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,by
      intro eq
      have hT : a∈T := eq ▸ (Bsub first)
      exact (Finset.mem_sdiff.mp hT).2 first⟩
    obtain ⟨F,⟨contained,pairs⟩,rem⟩ := ih T strict (Finset.sdiff_subset.trans sub)
    have apart (C) (hc : C∈F) : Disjoint B C := Finset.disjoint_left.mpr
      fun n hb hC => (Finset.mem_sdiff.mp ((contained C hc).1 hC)).2 hb
    refine ⟨insert B F,⟨?_,?_⟩,?_⟩
    · intro C hc
      rcases Finset.mem_insert.mp hc with rfl|old
      · exact ⟨Bsub,good⟩
      exact ⟨(contained C old).1.trans Finset.sdiff_subset,(contained C old).2⟩
    · intro C hC E hE ne
      rcases Finset.mem_insert.mp hC with rfl|hc
      · rcases Finset.mem_insert.mp hE with rfl|he
        · exact (ne rfl).elim
        · exact apart E he
      rcases Finset.mem_insert.mp hE with rfl|he
      · exact (apart C hc).symm
      · exact pairs C hc E he ne
    · have e : S \ (insert B F).biUnion id = T \ F.biUnion id := by
        ext n
        simp [T,Finset.biUnion_insert,not_or,and_assoc]
      rwa [e]

/-- With a fixed power of logarithmically many colors, for each fixed power
of the logarithm, disjoint monochromatic progressions leave fewer than
N divided by that power outside their union, for all sufficiently large N. -/
theorem pack_polylogarithmic_of_density {k : ℕ} (hk : 0 < k) (hdens : QuantitativeDensityBound k)
    (r p : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ color : ℕ → Fin ((⌈Real.log (N : ℝ)⌉₊ + 1)^r),
      ∃ F : Finset (Finset ℕ), Packing k color (Finset.Icc 1 N) F ∧
        (⌈Real.log (N : ℝ)⌉₊ + 1)^p * (Finset.Icc 1 N \ F.biUnion id).card < N := by
  obtain ⟨C,hC,tail⟩ := logarithmic_tail_of_density hdens ((p+r+1 : ℕ):ℝ)
  have rate : ∀ᶠ N : ℕ in atTop,
      (extremalNumber k N:ℝ) ≤ C*N/(Real.log N)^(p+r+1) := by
    simpa only [Real.rpow_natCast] using tail
  have budget := polylogarithmic_color_budget (extremalNumber k) (p+r) hC rate
  filter_upwards [budget] with N small
  intro color
  obtain ⟨F,pack,rem⟩ := pack_bounded_remainder hk color (Finset.Icc 1 N) (Finset.Subset.refl _)
  refine ⟨F,pack,(Nat.mul_le_mul_left _ rem).trans_lt ?_⟩
  simpa only [pow_add,Nat.mul_assoc] using small

end ProgressionRecognition

#print axioms ProgressionRecognition.pack_bounded_remainder
#print axioms ProgressionRecognition.pack_polylogarithmic_of_density
