import FibTail
import SieveBlocks

namespace FibSieve

open Nat Filter Finset
open scoped Topology

def fibCell (t : ℕ) : Cell := ⟨max 1 (fib t), fib (t-1), by omega⟩

theorem cell_hit {t : ℕ} (ht : 3 ≤ t) (x : ℕ) : (fibCell t).test x ↔ hit t x := by
  have h : 0 < fib t := fib_pos.mpr (by omega)
  simp only [fibCell,Cell.test,hit,max_eq_right (by omega : 1 ≤ fib t)]

def indices (T : ℕ) : List ℕ := (List.range (T+1)).filter (3 ≤ ·)

theorem in_indices {T t : ℕ} : t ∈ indices T ↔ 3 ≤ t ∧ t ≤ T := by
  simp [indices,and_comm]

def cutCells (T : ℕ) : List Cell := (indices T).map fibCell

theorem cut_iff (T x : ℕ) : avoids (cutCells T) x ↔ truncated T x := by
  simp only [avoids,cutCells,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  constructor
  · intro ok t lo hi
    exact fun h => ok t (in_indices.mpr ⟨lo,hi⟩) ((cell_hit lo _).mpr h)
  · intro ok t mem
    obtain ⟨lo,hi⟩ := in_indices.mp mem
    exact fun h => ok t lo hi ((cell_hit lo _).mp h)

noncomputable def finiteDensity (T : ℕ) : ℝ := blockMass allCell (cutCells T)

theorem finite_mean (T : ℕ) : HasDensity (truncated T) (finiteDensity T) := by
  apply mean_congr (avoid_density (cutCells T))
  exact fun x => congrArg mark (propext (cut_iff T x))

theorem finite_antitone : Antitone finiteDensity := by
  intro a b h
  apply le_of_tendsto_of_tendsto' (finite_mean b) (finite_mean a)
  intro N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Finset.sum_le_sum
  intro x _
  by_cases hb : truncated b x
  · have ha : truncated a x := fun t lo hi => hb t lo (hi.trans h)
    simp [mark,hb,ha]
  · unfold mark
    rw [if_neg hb]
    split <;> norm_num

theorem finite_nonneg (T : ℕ) : 0 ≤ finiteDensity T := by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (finite_mean T)
  intro N
  apply div_nonneg _ (Nat.cast_nonneg N)
  apply sum_nonneg
  intro x _
  unfold mark
  split <;> norm_num

noncomputable def sieveDensity : ℝ := ⨅ T, finiteDensity T

private theorem bounded : BddBelow (Set.range finiteDensity) :=
  ⟨0,by rintro _ ⟨T,rfl⟩; exact finite_nonneg T⟩

private theorem decays : Tendsto (fun T : ℕ => 6/(fib (T+1):ℝ)) atTop (𝓝 0) := by
  have big : Tendsto (fun T : ℕ => fib (T+1)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [eventually_ge_atTop B] with T h
    have le := Nat.le_fib_add_one (T+1)
    omega
  exact (tendsto_const_div_atTop_nhds_zero_nat (6:ℝ)).comp big

theorem mean_from_cuts {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} {d : ℕ → ℝ} {L : ℝ}
    (apprMean : ∀ T, HasMean (g T) (d T)) (lim : Tendsto d atTop (𝓝 L))
    (error : ∀ {T}, 3 ≤ T → ∀ N, 0 ≤ average (g T) N - average f N ∧
      average (g T) N - average f N ≤ 6/(fib (T+1):ℝ)) : HasMean f L := by
  rw [HasMean,Metric.tendsto_atTop]
  intro ε he
  have ep : 0 < ε/3 := by linarith
  obtain ⟨A,hA⟩ := Metric.tendsto_atTop.mp lim _ ep
  obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp decays _ ep
  let T := A+B+3
  have clos := hA T (by dsimp [T]; omega)
  have tiny := hB T (by dsimp [T]; omega)
  obtain ⟨C,hC⟩ := Metric.tendsto_atTop.mp (apprMean T) _ ep
  refine ⟨C,?_⟩
  intro N hN
  have appr := hC N hN
  have err := error (T:=T) (by dsimp [T]; omega) N
  simp only [Real.dist_eq,sub_zero,abs_lt] at clos tiny appr ⊢
  constructor <;> linarith [err.1,err.2]

theorem sieve_mean : HasDensity survives sieveDensity :=
  mean_from_cuts finite_mean (tendsto_atTop_ciInf finite_antitone bounded) truncated_error

theorem sieve_bounds {T : ℕ} (ht : 3 ≤ T) :
    finiteDensity T - 6/(fib (T+1):ℝ) ≤ sieveDensity ∧ sieveDensity ≤ finiteDensity T := by
  refine ⟨?_,ciInf_le bounded T⟩
  apply le_of_tendsto_of_tendsto' ((finite_mean T).sub tendsto_const_nhds) sieve_mean
  intro N
  have e := (truncated_error ht N).2
  change average (fun x => mark (truncated T x)) N - _ ≤ average (fun x => mark (survives x)) N
  linarith

/-- The original OEIS uses k and k+1 for the residue and modulus. -/
theorem oeis_density : HasDensity (fun x => ∀ k : ℕ, 1 < k → ¬ (x ≡ fib k [MOD fib (k+1)])) sieveDensity := by
  exact mean_congr sieve_mean (fun x => congrArg mark (propext (survives_original x)))

end FibSieve
