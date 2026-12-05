import FibDensity

namespace FibSieve
open Nat Filter Finset
open scoped Topology

noncomputable def localCut (c : Cell) (T : ℕ) : ℝ := blockMass c (cutCells T)
noncomputable def localDensity (c : Cell) : ℝ := ⨅ T, localCut c T

theorem local_cut_mean (c : Cell) (T : ℕ) :
    HasDensity (fun x => c.test x ∧ truncated T x) (localCut c T) := by
  apply mean_congr (block_density (cutCells T) c)
  intro x
  simp only [cut_iff]

theorem mark_imp {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases p : P
  · simp [mark,p,h p]
  · unfold mark
    rw [if_neg p]
    split <;> norm_num

theorem mean_order {f g : ℕ → ℝ} {a b : ℝ} (hf : HasMean f a) (hg : HasMean g b)
    (le : ∀ x, f x ≤ g x) : a ≤ b := by
  apply le_of_tendsto_of_tendsto' hf hg
  exact fun N => div_le_div_of_nonneg_right (sum_le_sum (fun x _ => le x)) (Nat.cast_nonneg N)

theorem local_mean (c : Cell) : HasDensity (fun x => c.test x ∧ survives x) (localDensity c) := by
  have anti : Antitone (localCut c) := fun _ _ h =>
    mean_order (local_cut_mean c _) (local_cut_mean c _)
      (fun x => mark_imp (fun ⟨cx,success⟩ => ⟨cx,fun t lo hi => success t lo (hi.trans h)⟩))
  have bdd : BddBelow (Set.range (localCut c)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨T,rfl⟩
    exact mean_order mean_zero (local_cut_mean c T) (fun x => by unfold mark; split <;> norm_num)
  apply mean_from_cuts (local_cut_mean c) (tendsto_atTop_ciInf anti bdd)
  intro T ht N
  have err := truncated_error ht N
  have comparisons (x : ℕ) : 0 ≤ mark (c.test x ∧ truncated T x)-mark (c.test x ∧ survives x) ∧
      mark (c.test x ∧ truncated T x)-mark (c.test x ∧ survives x) ≤
      mark (truncated T x)-mark (survives x) := by
    have incl : survives x → truncated T x := fun ok t lo _ => ok t lo
    have small := mark_imp incl
    by_cases cx : c.test x
    · simp only [cx,true_and,le_refl,and_true,sub_nonneg]
      exact small
    · simp only [cx,false_and,show mark False=0 by simp [mark],sub_self,le_refl,true_and,sub_nonneg]
      exact small
  simp only [average,←sub_div,←sum_sub_distrib] at err ⊢
  exact ⟨div_nonneg (sum_nonneg (fun x _ => (comparisons x).1)) (Nat.cast_nonneg _),
    (div_le_div_of_nonneg_right (sum_le_sum (fun x _ => (comparisons x).2)) (Nat.cast_nonneg _)).trans err.2⟩

def multiples (M : ℕ) (hM : 0 < M) : Cell := ⟨M,0,hM⟩

theorem multiple_test {M x : ℕ} (hM : 0 < M) : (multiples M hM).test x ↔ M ∣ x :=
  Nat.modEq_zero_iff_dvd

theorem coprime_pred {t : ℕ} (ht : 3 ≤ t) : (fib (t-1)).Coprime (fib t) := by
  have c := fib_coprime_fib_succ (t-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at c

theorem joint_coprime {M t x : ℕ} (ht : 3 ≤ t) (div : M ∣ x) (bad : hit t x) : M.Coprime (fib t) := by
  let g := M.gcd (fib t)
  have gx : g ∣ x := (Nat.gcd_dvd_left ..).trans div
  have gr : g ∣ fib (t-1) := ((bad.of_dvd (Nat.gcd_dvd_right M (fib t))).dvd_iff dvd_rfl).mp gx
  exact Nat.dvd_one.mp ((coprime_pred ht).gcd_eq_one ▸ Nat.dvd_gcd gr (Nat.gcd_dvd_right ..) : g ∣ 1)

theorem joint_hit_mean {M t : ℕ} (hM : 0 < M) (ht : 3 ≤ t) :
    ∃ d : ℝ, HasDensity (fun x => M ∣ x ∧ hit t x) d ∧ d ≤ 1/((M:ℝ)*fib t) := by
  by_cases co : M.Coprime (fib t)
  · refine ⟨_,?_,le_rfl⟩
    have H := mean_residue_pair hM (fib_pos.mpr (by omega : 0<t)) co 0 (fib (t-1))
    apply mean_congr H
    intro x
    rw [←mark_and]
    simp [hit,Nat.modEq_zero_iff_dvd]
  · refine ⟨0,?_,by positivity⟩
    apply mean_congr mean_zero
    intro x
    have no : ¬(M ∣ x ∧ hit t x) := fun h => co (joint_coprime ht h.1 h.2)
    simp [mark,no]

theorem step_loss {M t : ℕ} (hM : 0 < M) (ht : 3 ≤ t) :
    localCut (multiples M hM) (t-1) - localCut (multiples M hM) t ≤ 1/((M:ℝ)*fib t) := by
  obtain ⟨d,hd,le⟩ := joint_hit_mean hM ht
  apply le_trans _ le
  apply mean_order (mean_sub (local_cut_mean _ _) (local_cut_mean _ _)) hd
  intro x
  have s : truncated t x ↔ truncated (t-1) x ∧ ¬hit t x := by
    constructor
    · intro all
      exact ⟨fun j lo hi => all j lo (by omega),all t ht le_rfl⟩
    · intro ⟨prev,no⟩ j lo hi
      rcases eq_or_lt_of_le hi with rfl|less
      · exact no
      · exact prev j lo (by omega)
  simp only [multiple_test,s]
  by_cases a : M ∣ x <;> by_cases b : hit t x <;> by_cases c : truncated (t-1) x <;>
    simp [mark,a,b,c]

theorem loss_from {M p : ℕ} (hM : 0 < M) (hp : 3 ≤ p)
    (clear : ∀ t, 3 ≤ t → t < p → ∀ x, M ∣ x → ¬hit t x) :
    1/(M:ℝ) - 3/((M:ℝ)*fib p) ≤ localDensity (multiples M hM) := by
  let c := multiples M hM
  have base (T : ℕ) (Tlo : T < p) : localCut c T = 1/(M:ℝ) := by
    have H := mean_residue hM 0
    apply tendsto_nhds_unique (local_cut_mean c T)
    apply mean_congr H
    intro x
    have eq : c.test x ∧ truncated T x ↔ x ≡ 0 [MOD M] :=
      ⟨And.left,fun z => ⟨z,fun t lo hi => clear t lo (lt_of_le_of_lt hi Tlo) x (Nat.modEq_zero_iff_dvd.mp z)⟩⟩
    exact congrArg mark (propext eq.symm)
  have sum (l : ℕ) : 1/(M:ℝ) - localCut c (p-1+l) ≤
      (1/(M:ℝ)) * ∑ j ∈ range l, 1/(fib (p+j):ℝ) := by
    induction l with
    | zero => simp [base (p-1) (by omega)]
    | succ l ih =>
      have st := step_loss hM (t:=p+l) (by omega)
      rw [show p+l-1=p-1+l by omega] at st
      rw [show p-1+(l+1)=p+l by omega,sum_range_succ,mul_add]
      have eq : 1/((M:ℝ)*fib (p+l))=(1/(M:ℝ))*(1/(fib (p+l):ℝ)) := by ring
      rw [eq] at st
      change localCut c (p-1+l) -localCut c (p+l) ≤ _ at st
      linarith
  apply le_ciInf
  intro T
  by_cases early : T < p
  · rw [base T early]
    have : 0 ≤ 3/((M:ℝ)*fib p) := by positivity
    linarith
  · let l := T-(p-1)
    have eq : p-1+l=T := by dsimp [l]; omega
    have cutLoss := sum l
    rw [eq] at cutLoss
    have tails := fib_tail_sum (s:=p) (by omega) l
    have last : (0:ℝ) ≤ 1/(fib (p+l):ℝ) := by positivity
    have coarse : (∑ j ∈ range l, 1/(fib (p+j):ℝ)) ≤ 3*(1/(fib p:ℝ)) := by linarith
    have bound := cutLoss.trans (mul_le_mul_of_nonneg_left coarse (by positivity))
    have equal : (1/(M:ℝ))*(3*(1/(fib p:ℝ))) = 3/((M:ℝ)*fib p) := by ring
    rw [equal] at bound
    linarith

end FibSieve
