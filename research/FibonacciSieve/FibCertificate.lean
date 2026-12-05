import FibDensity

namespace FibSieve

/-- All integer comparisons in a cover certificate use the exact containment criterion. -/
def coversIndex (a t : ℕ) : Bool := decide (a ∣ t ∧ (t/a) ≡ 1 [MOD period a])

def goodCover (T : ℕ) (g : List (List ℕ)) : Bool :=
  g.flatten.all (fun a => decide (a ∈ indices T)) &&
    (indices T).all (fun t => g.flatten.any (fun a => coversIndex a t))

def asCells (g : List (List ℕ)) := g.map (List.map fibCell)

theorem cover_test {T : ℕ} {g : List (List ℕ)} (h : goodCover T g = true) (x : ℕ) :
    truncated T x ↔ avoids (asCells g).flatten x := by
  have H := Bool.and_eq_true_iff.mp h
  have inside (a : ℕ) (ha : a ∈ g.flatten) : a ∈ indices T := of_decide_eq_true (List.all_eq_true.mp H.1 a ha)
  have eq : (asCells g).flatten = g.flatten.map fibCell := by simp [asCells,List.map_flatten]
  rw [eq]
  constructor
  · rintro ok c mem bad
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    obtain ⟨lo,hi⟩ := in_indices.mp (inside a ha)
    exact ok a lo hi ((cell_hit lo _).mp bad)
  · intro ok t lo hi bad
    obtain ⟨a,ha,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp H.2 t (in_indices.mpr ⟨lo,hi⟩))
    obtain ⟨alo,_⟩ := in_indices.mp (inside a ha)
    have arith : a ∣ t ∧ (t/a) ≡ 1 [MOD period a] := of_decide_eq_true good
    have inc := (inclusion alo lo).mpr ⟨t/a,(Nat.mul_div_cancel' arith.1).symm,arith.2⟩
    exact ok _ (List.mem_map_of_mem ha) ((cell_hit alo _).mpr (inc _ bad))

theorem finite_certificate {T : ℕ} {g : List (List ℕ)} (cover : goodCover T g = true)
    (indep : independentBlocks (asCells g)) : finiteDensity T = (blocksMass (asCells g) : ℝ) := by
  have h := mean_congr (finite_mean T) (fun x => congrArg mark (propext (cover_test cover x)))
  exact tendsto_nhds_unique h (blocks_density _ indep)

def groups : List (List ℕ) :=
  [[3],
   [4,8,16,32,64,128],
   [5,10],
   [7,11,14,22,49,77,121],
   [13,26],
   [17,34],
   [19,38],
   [23,46],
   [29,58],
   [31,62],
   [37,74],
   [41,82],
   [43,86],
   [47,94],
   [53,106],
   [59,118],
   [61,122],
   [67],
   [71],
   [73],
   [79],
   [83],
   [89],
   [97],
   [101],
   [103],
   [107],
   [109],
   [113],
   [127]]

set_option maxRecDepth 20000 in
private theorem cover128 : goodCover 128 groups = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem independent128 : independentBlocks (asCells groups) := by decide +kernel

def lowerDigits : ℕ := 2187158435254497946899712

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem exact_interval :
    (lowerDigits : ℚ)/10^25 < blocksMass (asCells groups) - 6/(Nat.fib 129 : ℚ) ∧
    blocksMass (asCells groups) < (lowerDigits+1 : ℚ)/10^25 := by decide +kernel

/-- The first 25 digits after the decimal point, with strict inequalities. -/
theorem decimal_bounds :
    (lowerDigits : ℝ)/10^25 < sieveDensity ∧ sieveDensity < (lowerDigits+1 : ℝ)/10^25 := by
  have bound := sieve_bounds (by decide : 3 ≤ 128)
  rw [finite_certificate cover128 independent128] at bound
  have lo : (lowerDigits : ℝ)/10^25 < (blocksMass (asCells groups) : ℝ) - 6/(Nat.fib 129 : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_sub] using
      (Rat.cast_lt (K:=ℝ)).mpr exact_interval.1
  have hi : (blocksMass (asCells groups) : ℝ) < (lowerDigits+1 : ℝ)/10^25 := by
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_add,Rat.cast_one] using
      (Rat.cast_lt (K:=ℝ)).mpr exact_interval.2
  exact ⟨lo.trans_le bound.1,bound.2.trans_lt hi⟩

end FibSieve
