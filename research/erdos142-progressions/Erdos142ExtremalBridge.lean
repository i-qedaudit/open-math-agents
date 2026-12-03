import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Erdos142ColorArgument

/-! # Identifying the two extremal functions in Erdős problem 142 -/

namespace ProgressionRecognition
open Filter OAI.Erdos3 Asymptotics
open scoped Topology

/-- For lengths at least two, the set-based and tuple-based definitions of
a progression-free set agree, including the exclusion of zero difference. -/
theorem free_iff {k : ℕ} (hk : 1 < k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ APFree S k := by
  constructor
  · intro hfree h
    obtain ⟨a,d,hd,hin⟩ := h
    let f := fun i : ℕ => a+i*d
    let B := (Finset.range k).image f
    have inj : Function.Injective f := fun _ _ eq =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel eq)
    have card : B.card = k := by simp [B,Finset.card_image_of_injective _ inj]
    have sub : (B : Set ℕ) ⊆ S := by
      intro n hn
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
      exact hin i (Finset.mem_range.mp hi)
    have ap : (B : Set ℕ).IsAPOfLength k := by
      refine ⟨a,d,?_,?_⟩
      · simpa using congrArg (fun n : ℕ => (n : ℕ∞)) card
      · ext n
        simp [B,f]
    have le : (k : ℕ∞) ≤ 1 := hfree B sub ap
    have nk : k ≤ 1 := by exact_mod_cast le
    omega
  · intro hfree T sub ap
    obtain ⟨a,d,card,form⟩ := ap
    have hd : 0 < d := by
      by_contra! hz
      have zero : d=0 := by omega
      subst d
      have one : T ⊆ {a} := by
        rw [form]
        rintro n ⟨i,_,rfl⟩
        simp
      have bound := Set.encard_mono one
      rw [← ENat.card_coe_set_eq,card] at bound
      have le : (k : ℕ∞) ≤ 1 := by simpa using bound
      exact (by exact_mod_cast hk : (1 : ℕ∞) < k).not_ge le
    exfalso
    apply hfree
    refine ⟨a,d,hd,fun i hi => sub ?_⟩
    rw [form]
    exact ⟨i,by exact_mod_cast hi,by simp⟩

theorem maxCard_eq_extremalNumber {k : ℕ} (hk : 1 < k) (N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k N = extremalNumber k N := by
  apply le_antisymm
  · apply csSup_le'
    rintro _ ⟨S,sub,free,rfl⟩
    exact card_le_extremalNumber sub ((free_iff hk _).mp free)
  · obtain ⟨S,sub,free,card⟩ := exists_extremalSet (show 0 < k by omega) N
    rw [← card]
    apply le_csSup
    · refine ⟨N,?_⟩
      rintro _ ⟨T,hT,_,rfl⟩
      exact (Finset.card_le_card hT).trans_eq (Nat.card_Icc 1 N)
    · exact ⟨S,sub,(free_iff hk _).mpr free,rfl⟩

/-- Arbitrary logarithmic savings for the actual Formal Conjectures extremal number. -/
theorem maxCard_littleO_of_density {k : ℕ} (hk : 1 < k) (hdens : QuantitativeDensityBound k)
    (p : ℕ) : (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N : ℝ)) =o[atTop]
      (fun N : ℕ => (N : ℝ)/(Real.log (N:ℝ))^p) := by
  obtain ⟨C,_,tail⟩ := logarithmic_tail_of_density hdens ((p+1 : ℕ):ℝ)
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [tail,hlog.eventually_gt_atTop (max 1 (C/ε))] with N hs big
  have Lpos : 0 < Real.log (N:ℝ) := by
    have := (le_max_left 1 (C/ε)).trans_lt big
    linarith
  have cb : C / Real.log (N:ℝ) ≤ ε := by
    apply (div_le_iff₀ Lpos).mpr
    have := (div_lt_iff₀ hε).mp ((le_max_right 1 (C/ε)).trans_lt big)
    linarith
  rw [Real.rpow_natCast] at hs
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),maxCard_eq_extremalNumber hk]
  calc
    _ ≤ (C*N)/(Real.log N)^(p+1) := hs
    _ = (C/Real.log N)*((N:ℝ)/(Real.log N)^p) := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right cb (by positivity)

theorem length_two_maxCard (N : ℕ) : Set.IsAPOfLengthFree.maxCard 2 N ≤ 1 := by
  rw [maxCard_eq_extremalNumber (by decide)]
  obtain ⟨S,_,free,card⟩ := exists_extremalSet (k:=2) (by decide) N
  rw [← card]
  by_contra! big
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp big
  have impossible (x y : ℕ) (hx : x∈S) (hy : y∈S) (lt : x<y) : False := by
    apply free
    refine ⟨x,y-x,by omega,?_⟩
    intro i hi
    have shifted : x+(y-x)=y := by omega
    interval_cases i <;> simp_all
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact impossible a b ha hb lt
  · exact impossible b a hb ha gt

/-- The full lower variant of Erdős 142, including length two. -/
theorem lower_variant_of_density (h : QuantitativeDensityTheorem) (k : ℕ) (hk : 1 < k) :
    (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N : ℝ)) =o[atTop]
      (fun N : ℕ => (N : ℝ)/Real.log (N:ℝ)) := by
  by_cases two : k = 2
  · subst k
    have tail : Tendsto (fun N : ℕ => Real.log (N:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [tail.eventually (gt_mem_nhds hε),eventually_gt_atTop (1:ℕ)] with N small hN
    have hreal : 1 < (N:ℝ) := by exact_mod_cast hN
    have pos := Real.log_pos hreal
    have one : (Set.IsAPOfLengthFree.maxCard 2 N : ℝ) ≤ 1 := by exact_mod_cast length_two_maxCard N
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    apply one.trans
    rw [← mul_div_assoc]
    apply (le_div_iff₀ pos).mpr
    simpa using ((div_lt_iff₀ (zero_lt_one.trans hreal)).mp small).le
  · simpa only [pow_one] using maxCard_littleO_of_density hk (h k (by omega)) 1

end ProgressionRecognition

#print axioms ProgressionRecognition.free_iff
#print axioms ProgressionRecognition.maxCard_eq_extremalNumber
#print axioms ProgressionRecognition.maxCard_littleO_of_density
#print axioms ProgressionRecognition.lower_variant_of_density
