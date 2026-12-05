import BlockEvaluation

namespace SignedReturns

open Equiv SignedBallot
open scoped BigOperators Classical

/-- Prefix lengths at cumulative sums of a list of block lengths, including both endpoints. -/
def cutTimes : List ℕ → Finset ℕ
  | [] => {0}
  | d::ds => insert 0 ((cutTimes ds).image (fun k => d+k))

def prefixNat {n : ℕ} (y : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i, if i.val < k then y i else 0

def marked {n : ℕ} (ds : List ℕ) (y : Fin n → ℝ) : Prop :=
  legal y ∧ ∀ k ∈ cutTimes ds, prefixNat y k = 0

theorem cutTimes_zero (ds : List ℕ) : 0 ∈ cutTimes ds := by cases ds <;> simp [cutTimes]

theorem prefixNat_after {m n : ℕ} (y : Fin (m+n) → ℝ) (k : ℕ) :
    prefixNat y (m+k) = (∑ i : Fin m, firstBlock y i) + prefixNat (lastBlock y : Fin n → ℝ) k := by
  unfold prefixNat
  rw [Fin.sum_univ_add]
  have h (i : Fin m) : i.val < m+k := by omega
  simp only [firstBlock, lastBlock, Fin.val_castAdd, Fin.val_natAdd, h, if_true, Nat.add_lt_add_iff_left]

theorem marked_split {m n : ℕ} (ds : List ℕ) (y : Fin (m+n) → ℝ) :
    marked (m::ds) y ↔ bridge (firstBlock y : Fin m → ℝ) ∧ marked ds (lastBlock y : Fin n → ℝ) := by
  constructor
  · rintro ⟨hy, hcuts⟩
    have allCuts (k : ℕ) (hk : k ∈ cutTimes ds) : prefixNat y (m+k) = 0 :=
      hcuts _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
    have hz := allCuts 0 (cutTimes_zero ds)
    rw [prefixNat_after] at hz
    simp [prefixNat] at hz
    obtain ⟨ha, hb⟩ := (block_legal y hz).mp hy
    refine ⟨⟨ha,hz⟩, hb, fun k hk => ?_⟩
    have he := allCuts k hk
    rwa [prefixNat_after, hz, zero_add] at he
  · rintro ⟨⟨ha, hz⟩, hb, hcuts⟩
    refine ⟨(block_legal y hz).mpr ⟨ha,hb⟩, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hm
    · simp [prefixNat]
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
      rw [prefixNat_after,hz,zero_add,hcuts j hj]

def pairWays : List ℕ → ℕ
  | [] => 1
  | d::ds => splitWays d ds.sum * pairWays ds

/-- Signed count of true nonpositive walks constrained at specified prefix times. -/
theorem marked_evaluation (ds : List ℕ) (x : Fin ds.sum → ℝ) (hx : StrictMono x) :
    signedFor (marked ds) x = if symmetric x then orientation ds.sum * (pairWays ds : ℤ) else 0 := by
  induction ds with
  | nil =>
    have he : @marked 0 [] = bridge := by
      funext y
      apply propext
      simp [marked,cutTimes,prefixNat,bridge]
    change signedFor (@marked 0 []) x = _
    rw [he]
    exact evaluates_bridge x hx
  | cons d ds ih =>
    have he : @marked (d+ds.sum) (d::ds) =
        (fun y => bridge (firstBlock y : Fin d → ℝ) ∧ marked ds (lastBlock y : Fin ds.sum → ℝ)) := by
      funext y
      exact propext (marked_split ds y)
    change signedFor (@marked (d+ds.sum) (d::ds)) x = _
    rw [he, combine _ _ 1 (pairWays ds : ℤ) evaluates_bridge ih x hx]
    simp [pairWays]

def oddBlocks (ds : List ℕ) : ℕ := (ds.map (fun d => d%2)).sum

def denominator (ds : List ℕ) : ℕ := (ds.map (fun d => (d/2).factorial)).prod

theorem oddBlocks_mod (ds : List ℕ) : oddBlocks ds % 2 = ds.sum % 2 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (d%2+oddBlocks ds)%2=(d+ds.sum)%2
    omega

theorem denominator_pos (ds : List ℕ) : 0 < denominator ds := by
  induction ds with
  | nil => decide
  | cons d ds ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem pairWays_product (ds : List ℕ) :
    (oddBlocks ds = ds.sum%2 → pairWays ds * denominator ds = (ds.sum/2).factorial) ∧
    (oddBlocks ds ≠ ds.sum%2 → pairWays ds = 0) := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hm := oddBlocks_mod ds
    change (d%2+oddBlocks ds = (d+ds.sum)%2 →
      (splitWays d ds.sum * pairWays ds) * ((d/2).factorial * denominator ds) = ((d+ds.sum)/2).factorial) ∧
      (d%2+oddBlocks ds ≠ (d+ds.sum)%2 → splitWays d ds.sum * pairWays ds = 0)
    constructor
    · intro h
      have hs : d%2 ≤ (d+ds.sum)%2 := by omega
      have ht : oddBlocks ds = ds.sum%2 := by omega
      have hfac := Nat.choose_mul_factorial_mul_factorial (show d/2 ≤ (d+ds.sum)/2 by omega)
      rw [show (d+ds.sum)/2-d/2 = ds.sum/2 by omega] at hfac
      rw [splitWays, if_pos hs]
      calc
        _ = (((d+ds.sum)/2).choose (d/2) * (d/2).factorial) * (pairWays ds * denominator ds) := by ring
        _ = _ := by rw [ih.1 ht,hfac]
    · intro h
      by_cases hs : d%2 ≤ (d+ds.sum)%2
      · rw [ih.2 (by omega), mul_zero]
      · simp [splitWays,hs]

theorem pairWays_quotient (ds : List ℕ) : pairWays ds =
    if oddBlocks ds = ds.sum%2 then (ds.sum/2).factorial / denominator ds else 0 := by
  split_ifs with h
  · rw [← (pairWays_product ds).1 h, Nat.mul_div_cancel _ (denominator_pos ds)]
  · exact (pairWays_product ds).2 h

theorem marked_formula (ds : List ℕ) (x : Fin ds.sum → ℝ) (hx : StrictMono x) :
    signedFor (marked ds) x = if symmetric x ∧ oddBlocks ds = ds.sum%2 then
      orientation ds.sum * (((ds.sum/2).factorial / denominator ds : ℕ) : ℤ) else 0 := by
  rw [marked_evaluation ds x hx, pairWays_quotient]
  by_cases hs : symmetric x <;> by_cases ho : oddBlocks ds = ds.sum%2 <;> simp [hs,ho]

end SignedReturns
