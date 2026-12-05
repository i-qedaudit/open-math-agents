import SieveMean
import FibClass

namespace FibSieve

open Nat Filter Finset
open scoped Topology BigOperators

def truncated (T x : ℕ) : Prop := ∀ t, 3 ≤ t → t ≤ T → ¬hit t x

theorem residue_bounds {t : ℕ} (h : 3 ≤ t) :
    fib (t-1) < fib t ∧ fib t ≤ 2*fib (t-1) := by
  refine ⟨(fib_lt_fib (by omega)).mpr (by omega),?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ t by omega)
  simp only [Nat.reduceSubDiff] at *
  rw [fib_add_two]
  have mono := fib_le_fib_succ (n:=k)
  omega

theorem frac_hit {t : ℕ} (ht : 3 ≤ t) (N : ℕ) :
    average (fun x => mark (hit t x)) N ≤ 2/(fib t : ℝ) := by
  let m := fib t
  let b := fib (t-1)
  have hm : 0 < m := fib_pos.mpr (by omega)
  obtain ⟨bl,tw⟩ := residue_bounds ht
  have mb : b < m := bl
  have bound : m * Nat.count (fun x => x ≡ b [MOD m]) N ≤ 2*N := by
    rw [Nat.count_modEq_card N hm b,Nat.mod_eq_of_lt mb]
    have eq := Nat.mod_add_div N m
    split_ifs with test
    · rw [Nat.mul_add,Nat.mul_one]
      change m ≤ 2*b at tw
      omega
    · simp only [add_zero]
      omega
  by_cases nz : N=0
  · simp [nz,average,show (0:ℝ) ≤ 2/(fib t : ℝ) by positivity]
  change ((∑ x ∈ range N, mark (x ≡ b [MOD m])) / (N:ℝ)) ≤ 2/(m:ℝ)
  rw [count_mark]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast (by simpa [Nat.mul_comm] using bound : Nat.count (fun x => x ≡ b [MOD m]) N * m ≤ 2*N)

private theorem ratio_step {s : ℕ} (hs : 2 ≤ s) :
    1/(fib s : ℝ) ≤ 3*(1/(fib s : ℝ)-1/(fib (s+1) : ℝ)) := by
  have p : 0 < fib s := fib_pos.mpr (by omega)
  have q : 0 < fib (s+1) := fib_pos.mpr (by omega)
  have dbl := (residue_bounds (t:=s+1) (by omega)).2
  have bound : 3*fib s ≤ 2*fib (s+1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hs
    have mono := fib_le_fib_succ (n:=k)
    rw [show k+2+1=(k+1)+2 by omega,fib_add_two (n:=k+1),fib_add_two (n:=k)]
    omega
  have B : 3*(fib s : ℝ) ≤ 2*(fib (s+1) : ℝ) := by exact_mod_cast bound
  field_simp
  linarith

theorem fib_tail_sum {s : ℕ} (hs : 2 ≤ s) (l : ℕ) :
    (∑ j ∈ range l, 1/(fib (s+j):ℝ)) ≤ 3*(1/(fib s:ℝ)-1/(fib (s+l):ℝ)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have st := ratio_step (s:=s+l) (by omega)
    rw [←Nat.add_assoc]
    linarith

theorem hit_index {t x : ℕ} (ht : 3 ≤ t) (hx : hit t x) : t ≤ x+2 := by
  obtain ⟨lt,_⟩ := residue_bounds ht
  have bound : fib (t-1) ≤ x := by
    change x % fib t = fib (t-1) % fib t at hx
    rw [Nat.mod_eq_of_lt lt] at hx
    exact hx ▸ Nat.mod_le _ _
  have h := Nat.le_fib_add_one (t-1)
  omega

theorem truncated_error {T : ℕ} (ht : 3 ≤ T) (N : ℕ) :
    0 ≤ average (fun x => mark (truncated T x)) N - average (fun x => mark (survives x)) N ∧
    average (fun x => mark (truncated T x)) N - average (fun x => mark (survives x)) N ≤
      6/(fib (T+1) : ℝ) := by
  classical
  let s := T+1
  let l := N+3
  have one (x : ℕ) (xb : x < N) :
      0 ≤ mark (truncated T x)-mark (survives x) ∧
      mark (truncated T x)-mark (survives x) ≤ ∑ j ∈ range l, mark (hit (s+j) x) := by
    have nn (j : ℕ) : 0 ≤ mark (hit (s+j) x) := by unfold mark; split <;> norm_num
    have nonneg := Finset.sum_nonneg (s:=range l) (fun j _ => nn j)
    by_cases full : survives x
    · have small : truncated T x := fun t h _ => full t h
      simp [mark,small,full] at *
      exact nonneg
    by_cases small : truncated T x
    · obtain ⟨t,h,yes⟩ : ∃ t, 3 ≤ t ∧ hit t x := by simpa [survives] using full
      have far : T < t := by by_contra! le; exact small t h le yes
      have jlt : t-s < l := by have := hit_index h yes; dsimp [s,l]; omega
      have eq : s+(t-s)=t := by dsimp [s]; omega
      have pos := single_le_sum (f:=fun j => mark (hit (s+j) x)) (fun j _ => nn j)
        (mem_range.mpr jlt)
      rw [eq] at pos
      simpa [mark,small,full,yes] using pos
    · simpa [mark,small,full] using nonneg
  have zeroN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have av : average (fun x => mark (truncated T x)) N - average (fun x => mark (survives x)) N =
      (∑ x ∈ range N, (mark (truncated T x)-mark (survives x))) / N := by
    simp [average,sum_sub_distrib,sub_div]
  rw [av]
  refine ⟨div_nonneg (sum_nonneg (fun x h => (one x (mem_range.mp h)).1)) zeroN,?_⟩
  calc
    _ ≤ (∑ x ∈ range N, ∑ j ∈ range l, mark (hit (s+j) x))/(N:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun x h => (one x (mem_range.mp h)).2)) zeroN
    _ = ∑ j ∈ range l, average (fun x => mark (hit (s+j) x)) N := by
      rw [sum_comm]; simp [average,Finset.sum_div]
    _ ≤ ∑ j ∈ range l, 2/(fib (s+j):ℝ) :=
      sum_le_sum (fun j _ => frac_hit (by dsimp [s]; omega) _)
    _ ≤ 6/(fib (T+1):ℝ) := by
      have tails := fib_tail_sum (s:=s) (by dsimp [s]; omega) l
      have last : (0:ℝ) ≤ 1/(fib (s+l):ℝ) := by positivity
      simp_rw [show ∀ y : ℝ, 2/y=2*(1/y) by intro; ring]
      rw [←mul_sum]
      change _ ≤ 6/(fib s:ℝ)
      rw [show ∀ y : ℝ, 6/y = 6*(1/y) by intro; ring]
      linarith

end FibSieve
