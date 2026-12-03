import OMAReductions.R_oeis_a401145_R1
import Mathlib

/-!
# Prime-plus-square representations and two distinct parts

For an even sum `2*k`, write the parts as `k-t` and `k+t`. The prime
condition then says that `(k+1)^2-1` is the sum of the square `t^2`
and a prime. Any such representation gives two distinct positive parts.

The cutoff 21679 is the largest known nonsquare exception to the
prime-plus-square problem (OEIS A020495). Hardy and Littlewood's
Conjecture H concerns sufficiently large nonsquares. The explicit
cutoff is an additional conjecture, discussed in
https://doi.org/10.1515/forum-2025-0172. Only the two families of
square predecessors above this cutoff occur in the hypotheses.
The finite range is verified below by trial division through the
square root. Dirichlet's theorem supplies two-part witnesses arbitrarily
far out in every even arithmetic progression. The factorial construction
shows that the smaller part cannot be bounded uniformly.

The partition conjecture is recorded at https://oeis.org/A401145.
-/

namespace OMA.R_oeis_a401145_R1_H2_R1
open Finset

/-- Completing the square gives both directions, including distinctness of the parts. -/
theorem two_parts_iff {k : ℕ} (hk : 2 ≤ k) :
    (∃ x y : ℕ, 0 < x ∧ x < y ∧ x+y=2*k ∧ (2*k+x*y).Prime) ↔
      ∃ p t : ℕ, p.Prime ∧ (k+1)^2 = t^2+p+1 := by
  constructor
  · rintro ⟨x,y,_,hxy,hs,hp⟩
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show x ≤ k by omega)
    have hy : y=x+2*t := by omega
    refine ⟨2*k+x*y,t,hp,?_⟩
    rw [ht,hy]
    ring
  · rintro ⟨p,t,hp,he⟩
    have htk : t ≤ k := by
      by_contra! ht
      have z := Nat.pow_le_pow_left (show k+1 ≤ t by omega) 2
      omega
    have hn : t ≠ 0 := by
      rintro rfl
      have e : p=k*(k+2) := by nlinarith
      exact (Nat.not_prime_mul (by omega) (by omega)) (e ▸ hp)
    have hlt : t < k := by
      by_contra! h
      have e : t=k := by omega
      subst t
      have e : p=2*k := by nlinarith
      exact (Nat.not_prime_mul (by decide) (by omega)) (e ▸ hp)
    obtain ⟨x,hk'⟩ := Nat.exists_eq_add_of_le htk
    have e : 2*k+x*(k+t)=p := by rw [hk'] at he ⊢; nlinarith
    exact ⟨x,k+t,by omega,by omega,by omega,e.symm ▸ hp⟩

theorem pair_witness {k x y : ℕ} (hx : 0<x) (hxy : x<y) (hs : x+y=2*k)
    (hp : (2*k+x*y).Prime) :
    ∃ s : Finset ℕ, (∀ a∈s, 0<a) ∧ ∑ a∈s,a=2*k ∧ (2*k+∏ a∈s,a).Prime := by
  refine ⟨{x,y},?_,?_,?_⟩
  · intro a ha
    simp only [mem_insert, mem_singleton] at ha
    omega
  · simpa [ne_of_lt hxy] using hs
  · simpa [ne_of_lt hxy] using hp


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem below_cutoff {k : ℕ} (hk : 2≤k) (hu : k<147) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ x+y=2*k ∧ (2*k+x*y).Prime := by
  let testPrime := fun z : ℕ => decide (2 ≤ z) &&
    (List.range (z.sqrt+1)).all (fun d => decide (d<2) || decide (z%d ≠ 0))
  have sound {z : ℕ} (hz : testPrime z=true) : z.Prime := by
    change (decide (2 ≤ z) && _) = true at hz
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hz
    obtain ⟨lo,hd⟩ := hz
    refine Nat.prime_def_le_sqrt.mpr ⟨lo,?_⟩
    intro d dlo dhi dvd
    have h := List.all_eq_true.mp hd d (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (fun hl => by omega) (fun hm => hm (Nat.mod_eq_zero_of_dvd dvd))
  have checked : (List.range 147).all (fun v => decide (v<2) ||
      (List.range 12).any (fun j => decide (2*j+1<v) &&
        testPrime (2*v+(2*j+1)*(2*v-(2*j+1))))) = true := by decide +kernel
  have h := List.all_eq_true.mp checked k (List.mem_range.mpr hu)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true] at h
  rcases h with h | ⟨j,_,hlt,hp⟩
  · omega
  · exact ⟨2*j+1,2*k-(2*j+1),by omega,by omega,by omega,sound hp⟩

/-- One choice of the smaller part works arbitrarily far out in each even progression. -/
theorem pairs_in_every_progression (q r B : ℕ) :
    ∃ j > B, ∃ x y : ℕ, 0 < x ∧ x < y ∧
      x+y = 2*(r+(q+1)*j) ∧ (x+y+x*y).Prime := by
  let x := 2*q+1
  let D := x+1
  let s := 2*r+1+D*(B+1)
  let a := x+s+x*s
  have ha : a+1=D*(s+1) := by dsimp [a,D]; ring
  have hc : a.Coprime (a+1) := by simp
  have hcD : a.Coprime D := hc.coprime_dvd_right ⟨s+1,ha⟩
  have hD : D^2 ≠ 0 := by dsimp [D,x]; positivity
  obtain ⟨p,hp,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq a hD (hcD.pow_right 2)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hp.le).mp he.symm
  refine ⟨B+2+t, by omega, x, s+D*t, by dsimp [x]; omega, ?_, ?_, ?_⟩
  · have hd : D ≤ D*(B+1) := Nat.le_mul_of_pos_right D (by omega)
    dsimp only [s,D] at hd ⊢
    omega
  · dsimp [s,D,x]
    ring
  · have e : x+(s+D*t)+x*(s+D*t)=p := by rw [ht]; dsimp [a,D]; ring
    exact e.symm ▸ hprime

/-- Taking twice a factorial squared rules out every smaller part up to a given bound. -/
theorem no_bounded_smaller_part (B : ℕ) :
    ∃ k > B, ∀ x y : ℕ, 0 < x → x < y → x+y=2*k → (2*k+x*y).Prime → B < x := by
  let F := (B+2).factorial
  have hF : B+2 ≤ F := Nat.self_le_factorial _
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ F by omega)
  refine ⟨F^2, ?_, ?_⟩
  · have h := Nat.pow_le_pow_left hF 2
    nlinarith
  intro x y hx hxy hsum hp
  by_contra! small
  by_cases xone : x=1
  · subst x
    have e : 2*F^2+1*y=(2*t+1)*(2*t+3) := by
      rw [ht] at hsum ⊢
      nlinarith
    have htpos : 0<t := by omega
    exact Nat.not_prime_mul (by omega) (by omega) (e ▸ hp)
  · have divF : x ∣ F := Nat.dvd_factorial hx (by omega)
    have divK : x ∣ F^2 := by simpa [pow_two] using dvd_mul_of_dvd_left divF F
    have tot : x ∣ 2*F^2+x*y := dvd_add (dvd_mul_of_dvd_right divK 2) (dvd_mul_right x y)
    rcases hp.eq_one_or_self_of_dvd x tot with h | h <;> omega

theorem preceding_square {m : ℕ} (hm : 2 ≤ m) : ¬ IsSquare (m^2-1) := by
  rintro ⟨t,he⟩
  have base : 4 ≤ m^2 := by simpa using Nat.pow_le_pow_left hm 2
  have h : m^2=t^2+1 := by rw [sq t]; omega
  have hlt : t < m := by
    by_contra! le
    have cmp := Nat.pow_le_pow_left le 2
    omega
  have cmp := Nat.pow_le_pow_left (show t+1 ≤ m by omega) 2
  have ht : t=0 := by nlinarith
  subst t
  norm_num at h
  omega

/-- The odd predecessors of the even squares have residue three modulo four. -/
def H1 : Prop := ∀ j : ℕ, 21679 < 4*j^2-1 →
  ∃ p t : ℕ, p.Prime ∧ 4*j^2=t^2+p+1

/-- The even predecessors of the odd squares are four times two consecutive integers. -/
def H2 : Prop := ∀ j : ℕ, 21679 < 4*j*(j+1) →
  ∃ p t : ℕ, p.Prime ∧ 4*j*(j+1)=t^2+p

theorem of_explicit_prime_plus_square
    (h : ∀ N : ℕ, 21679<N → ¬IsSquare N → ∃ p t : ℕ, p.Prime ∧ N=t^2+p) : H1 ∧ H2 := by
  constructor
  · intro j hj
    have jp : 0 < j := by
      by_contra! hz
      have hz' : j=0 := by omega
      rw [hz'] at hj
      norm_num at hj
    have sqe : (2*j)^2=4*j^2 := by ring
    have hn := preceding_square (m:=2*j) (by omega)
    rw [sqe] at hn
    obtain ⟨p,t,hp,ht⟩ := h _ hj hn
    exact ⟨p,t,hp,by omega⟩
  · intro j hj
    have jp : 0 < j := by
      by_contra! hz
      have hz' : j=0 := by omega
      rw [hz'] at hj
      norm_num at hj
    have sqe : (2*j+1)^2=4*j*(j+1)+1 := by ring
    have hn := preceding_square (m:=2*j+1) (by omega)
    rw [sqe] at hn
    exact h _ hj (by simpa using hn)

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1.H2 := by
  intro hodd heven n hn hpar
  obtain ⟨k,hk⟩ := hpar
  have hn' : n=2*k := by omega
  subst n
  have low : 2≤k := by omega
  have pair : ∃ x y : ℕ, 0 < x ∧ x < y ∧ x+y=2*k ∧ (2*k+x*y).Prime := by
    by_cases hsmall : k<147
    · exact below_cutoff low hsmall
    apply (two_parts_iff low).mpr
    have lb := Nat.pow_le_pow_left (show 148 ≤ k+1 by omega) 2
    norm_num at lb
    rcases Nat.even_or_odd (k+1) with ⟨j,hj⟩ | ⟨j,hj⟩
    · have eq : (k+1)^2=4*j^2 := by rw [hj]; ring
      obtain ⟨p,t,hp,h⟩ := hodd j (by omega)
      exact ⟨p,t,hp,by omega⟩
    · have eq : (k+1)^2=4*j*(j+1)+1 := by rw [hj]; ring
      obtain ⟨p,t,hp,h⟩ := heven j (by omega)
      exact ⟨p,t,hp,by omega⟩
  obtain ⟨x,y,hx,hxy,hs,hp⟩ := pair
  simpa only [two_mul] using pair_witness hx hxy hs hp

end OMA.R_oeis_a401145_R1_H2_R1
