import FirstReturn
import LateMarked

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

/-- The prefixes of sum zero are exactly the cumulative block lengths, including 0. -/
def exactCuts {n : ℕ} (ds : List ℕ) (y : Fin n → ℝ) : Prop :=
  bridge y ∧ ∀ k : Fin (n+1), prefixSum y k=0 ↔ k.val ∈ cutTimes ds

theorem cut_after {m : ℕ} (hm : 0 < m) (ds : List ℕ) (k : ℕ) :
    m+k ∈ cutTimes (m::ds) ↔ k ∈ cutTimes ds := by
  simp only [cutTimes,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro (he | ⟨j,hj,he⟩)
    · omega
    · simpa only [Nat.add_left_cancel he] using hj
  · exact fun hk => Or.inr ⟨k,hk,rfl⟩

theorem no_interior_cut {m k : ℕ} (ds : List ℕ) (hp : 0<k) (hk : k<m) : k ∉ cutTimes (m::ds) := by
  intro h
  rcases Finset.mem_insert.mp h with he | hh
  · omega
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh
    omega

theorem exactCuts_split {m n : ℕ} (hm : 0<m) (ds : List ℕ) (y : Fin (m+n) → ℝ) :
    exactCuts (m::ds) y ↔ primitive (firstBlock y : Fin m → ℝ) ∧ exactCuts ds (lastBlock y : Fin n → ℝ) := by
  constructor
  · rintro ⟨hy, hall⟩
    have hcut : m ∈ cutTimes (m::ds) := (cut_after hm ds 0).mpr (cutTimes_zero ds)
    have hprefix := (hall (firstTime n (Fin.last m))).mpr hcut
    obtain ⟨hl,hr⟩ := (bridge_pin_iff y).mp ⟨hy,hprefix⟩
    refine ⟨⟨?_, hl.2⟩, hr, fun k => ?_⟩
    · intro j hj
      apply lt_of_le_of_ne (hl.1 j.castSucc)
      intro he
      have hmem := (hall (firstTime n j.castSucc)).mp ((firstTime_prefix y j.castSucc).trans he)
      exact no_interior_cut ds hj j.isLt hmem
    · have h := hall (lastTime m k)
      rw [lastTime_prefix,hl.2,zero_add] at h
      exact h.trans (cut_after hm ds k.val)
  · rintro ⟨hp,hr,hall⟩
    refine ⟨((bridge_pin_iff y).mpr ⟨⟨firstBlock_legal hm y hp,hp.2⟩,hr⟩).1, fun k => ?_⟩
    by_cases hk : k.val<m
    · by_cases hz : k.val=0
      · simp [prefixSum,hz,cutTimes_zero]
      · let j : Fin m := ⟨k.val,hk⟩
        have he : k=firstTime n j.castSucc := Fin.ext rfl
        have hn : prefixSum y k ≠ 0 := by
          rw [he,firstTime_prefix]
          exact (hp.1 j (Nat.pos_of_ne_zero hz)).ne
        exact iff_of_false hn (no_interior_cut ds (Nat.pos_of_ne_zero hz) hk)
    · let j : Fin (n+1) := ⟨k.val-m,by omega⟩
      have he : k=lastTime m j := by apply Fin.ext; change k.val=m+(k.val-m); omega
      rw [he,lastTime_prefix,hp.2,zero_add]
      exact (hall j).trans (cut_after hm ds j.val).symm

theorem exactCuts_evaluation (ds : List ℕ) (hd : ∀ d ∈ ds, 0<d) (x : Fin ds.sum → ℝ) (hx : StrictMono x) :
    signedFor (exactCuts ds) x = if symmetric x then
      orientation ds.sum * ((-1 : ℤ)^(unitCount ds.sum+ds.length) * (pairWays ds : ℤ)) else 0 := by
  induction ds with
  | nil =>
    have he : @exactCuts 0 [] = bridge := by
      funext y
      apply propext
      refine ⟨fun h => h.1, fun h => ⟨h, fun k => ?_⟩⟩
      simp [prefixSum,cutTimes]
    change signedFor (@exactCuts 0 []) x = _
    rw [he]
    simpa [pairWays,unitCount] using evaluates_bridge x hx
  | cons d ds ih =>
    have hp : 0<d := hd d List.mem_cons_self
    have ht : ∀ j ∈ ds, 0<j := fun j hj => hd j (List.mem_cons_of_mem _ hj)
    have he : @exactCuts (d+ds.sum) (d::ds) =
        (fun y => primitive (firstBlock y : Fin d → ℝ) ∧ exactCuts ds (lastBlock y : Fin ds.sum → ℝ)) := by
      funext y
      exact propext (exactCuts_split hp ds y)
    change signedFor (@exactCuts (d+ds.sum) (d::ds)) x = _
    rw [he,combine _ _ _ _ (evaluates_primitive hp) (ih ht) x hx]
    simp only [List.sum_cons,List.length_cons,pairWays,Nat.cast_mul]
    have hval : (splitWays d ds.sum : ℤ) * (-1 : ℤ)^(unitCount d-1) *
        ((-1 : ℤ)^(unitCount ds.sum+ds.length) * (pairWays ds : ℤ)) =
        (-1 : ℤ)^(unitCount (d+ds.sum)+(ds.length+1)) * ((splitWays d ds.sum : ℤ) * (pairWays ds : ℤ)) := by
      by_cases ho : d%2 ≤ (d+ds.sum)%2
      · have hex : unitCount (d+ds.sum)+(ds.length+1) = ((unitCount d-1)+(unitCount ds.sum+ds.length))+2 := by
          unfold unitCount
          omega
        rw [hex,pow_add,pow_add]
        ring
      · simp [splitWays,ho]
    rw [hval]

theorem length_le_units (ds : List ℕ) (hd : ∀ d ∈ ds, 0<d) (ho : oddBlocks ds=ds.sum%2) :
    ds.length ≤ unitCount ds.sum := by
  have lower (xs : List ℕ) (hp : ∀ d ∈ xs, 0<d) : 2*xs.length ≤ xs.sum+oddBlocks xs := by
    induction xs with
    | nil => decide
    | cons d xs ih =>
      have h := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
      have hpos := hp d List.mem_cons_self
      change 2*(xs.length+1) ≤ (d+xs.sum)+(d%2+oddBlocks xs)
      omega
  have hh := lower ds hd
  unfold unitCount
  omega

theorem exactCuts_formula (ds : List ℕ) (hd : ∀ d ∈ ds, 0<d) (x : Fin ds.sum → ℝ) (hx : StrictMono x) :
    signedFor (exactCuts ds) x = if symmetric x ∧ oddBlocks ds=ds.sum%2 then
      orientation ds.sum * (-1 : ℤ)^(unitCount ds.sum-ds.length) *
        (((ds.sum/2).factorial / denominator ds : ℕ) : ℤ) else 0 := by
  rw [exactCuts_evaluation ds hd x hx,pairWays_quotient]
  by_cases hs : symmetric x <;> by_cases ho : oddBlocks ds=ds.sum%2
  · have hh := length_le_units ds hd ho
    have he : unitCount ds.sum+ds.length=(unitCount ds.sum-ds.length)+2*ds.length := by omega
    simp [hs,ho,he,pow_add,pow_mul,mul_assoc]
  all_goals simp [hs,ho]

def lateCutEvent (ds : List ℕ) (σ : Perm (Fin ds.sum)) : Prop := lateGrowing σ ∧
  ∀ k : Fin (ds.sum+1), ((∑ i, if i.val < k.val then ((σ i).val : ℝ)+1 else 0) =
    (k.val : ℝ)*((ds.sum : ℝ)+1)/2 ↔ k.val ∈ cutTimes ds)

noncomputable def lateCutCount (ds : List ℕ) (s : ℤ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin ds.sum) => lateCutEvent ds σ ∧ (Perm.sign σ : ℤ)=s).card

theorem late_exactCuts_formula (ds : List ℕ) (hd : ∀ d ∈ ds, 0<d) :
    (lateCutCount ds 1 : ℤ) - lateCutCount ds (-1) =
      if oddBlocks ds=ds.sum%2 then orientation ds.sum * (-1 : ℤ)^(unitCount ds.sum-ds.length) *
        (((ds.sum/2).factorial / denominator ds : ℕ) : ℤ) else 0 := by
  have he (σ : Perm (Fin ds.sum)) : lateCutEvent ds σ ↔ exactCuts ds (centered ds.sum ∘ σ) := by
    unfold lateCutEvent
    have hz : (∑ i, (centered ds.sum ∘ σ) i)=0 := (Equiv.sum_comp σ _).trans (symmetric_total _ (centered_symmetric _))
    simp only [exactCuts,bridge,late_iff_legal,hz,and_true]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro k
    have heq : ((∑ i, if i.val < k.val then ((σ i).val : ℝ)+1 else 0) = (k.val : ℝ)*((ds.sum : ℝ)+1)/2) ↔
        prefixSum (centered ds.sum ∘ σ) k = 0 := by
      rw [centered_prefix,mul_comm ((ds.sum : ℝ)+1)]
      constructor <;> intro h <;> linarith
    exact ⟨fun h => heq.symm.trans h, fun h => heq.trans h⟩
  have hcount : (lateCutCount ds 1 : ℤ) - lateCutCount ds (-1) = signedFor (exactCuts ds) (centered ds.sum) := by
    unfold lateCutCount signedFor
    rw [← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : exactCuts ds (centered ds.sum ∘ σ)
    · rcases Int.units_eq_one_or (Perm.sign σ) with hp | hp <;> simp only [h, (he σ).mpr h, hp,
        true_and,if_true,Units.val_one,Units.val_neg] <;> decide
    · simp only [h, mt (he σ).mp h,false_and,if_false,sub_zero]
  rw [hcount,exactCuts_formula ds hd _ (centered_strict _)]
  simp [centered_symmetric]

end SignedReturns
