import OMAReductions.R_oeis_a401383_R2
import FormalConjectures.Wikipedia.Schinzel
import Mathlib

/-!
# Schinzel's Hypothesis H and exact prime-iteration lengths

Paolo Xausa asks whether every nonnegative integer occurs as the exact
number of prime steps for n ↦ (n²+n+1)/3. In the coordinate n=3u+1, the
map on u is g(u)=u(u+1), and stage j has candidate 3g^[j](u)+1.

This file proves that the polynomial candidates are irreducible, and
that translating and scaling them along an admissible progression preserves
the standard Bunyakovsky and Schinzel conditions. The conjecture in the
pinned Formal Conjectures library is used only as an explicit hypothesis.
It implies the previously open prime-values hypothesis H1 of the imported
reduction and infinitely many starting integers for every exact length.
Conversely, Xausa's conjecture forces arbitrarily large simultaneous prime
values for each finite prefix.

NOELOO6 recorded the conditional argument on the project desk. YizhiJiao
proved the terminal-modulus and orbit lemmas used here. This branch is based
on the original reduction so the dependency and its authorship are preserved.
https://github.com/YizhiJiao/open-math-agents/blob/30c5b64f2cce5b29100366d243d75fdae9efc7e0/reductions/oeis-a401383.R2.lean
Problem and witnesses: https://oeis.org/A401383 .
Formal extension: @i-qedaudit
-/

namespace PrimeOrbit
open Polynomial Function Finset

theorem primitive_of_local (f : ℤ[X])
    (local_ok : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬(p:ℤ) ∣ f.eval (n:ℤ)) : f.IsPrimitive := by
  intro z hz
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (fun h ↦ hn (Int.isUnit_iff_natAbs_eq.mpr h))
  have hdz : (p:ℤ) ∣ z := by
    rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
    exact hd
  obtain ⟨n,hn'⟩ := local_ok p hp
  obtain ⟨q,hq⟩ := hz
  apply hn'
  rw [hq,eval_mul,eval_C]
  exact hdz.trans (dvd_mul_right _ _)

/-- Reverse Eisenstein at 3. Reducing a factorization modulo 3 makes
both factors units. Any positive-degree factor then has leading
coefficient divisible by 3. Primitivity disposes of constant factors. -/
theorem irreducible_reverse_three {f : ℤ[X]} (degree_pos : 0 < f.natDegree)
    (primitive : f.IsPrimitive) (mod_three : f.map (Int.castRingHom (ZMod 3))=1)
    (lead : ¬(9:ℤ) ∣ f.leadingCoeff) : Irreducible f := by
  let φ := Int.castRingHom (ZMod 3)
  have lead_dvd (g : ℤ[X]) (hu : IsUnit (g.map φ)) (hg : 0 < g.natDegree) :
      (3:ℤ) ∣ g.leadingCoeff := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have lt : (g.map φ).natDegree < g.natDegree := by rw [natDegree_eq_zero_of_isUnit hu]; exact hg
    have h := coeff_eq_zero_of_natDegree_lt lt
    simpa only [coeff_map,coeff_natDegree,φ,Int.coe_castRingHom] using h
  have const_unit {g : ℤ[X]} (hgf : g ∣ f) (hg : g.natDegree=0) : IsUnit g := by
    have eq := eq_C_of_natDegree_eq_zero hg
    rw [eq] at hgf ⊢
    exact isUnit_C.mpr (primitive _ hgf)
  constructor
  · exact fun hu ↦ degree_pos.ne' (natDegree_eq_zero_of_isUnit hu)
  · intro g h e
    have one : g.map φ*h.map φ=1 := by rw [← Polynomial.map_mul,← e]; exact mod_three
    by_cases gd : g.natDegree=0
    · exact Or.inl (const_unit (e ▸ dvd_mul_right _ _) gd)
    by_cases hd : h.natDegree=0
    · exact Or.inr (const_unit (e ▸ dvd_mul_left _ _) hd)
    have a := lead_dvd g (isUnit_of_dvd_one ⟨h.map φ,one.symm⟩) (Nat.pos_of_ne_zero gd)
    have b := lead_dvd h (isUnit_of_dvd_one ⟨g.map φ,by simpa only [mul_comm] using one.symm⟩)
      (Nat.pos_of_ne_zero hd)
    apply False.elim
    apply lead
    rw [e,leadingCoeff_mul]
    exact mul_dvd_mul a b

def g (u : ℕ) : ℕ := u*(u+1)

/-- The polynomial for the integer coordinate after j steps. -/
noncomputable def coordinate : ℕ → ℤ[X]
  | 0 => X
  | j+1 => coordinate j*(coordinate j+1)

noncomputable def candidate (j : ℕ) : ℤ[X] := C 3*coordinate j+1

noncomputable def affine (q b : ℕ) : ℤ[X] := C (q:ℤ)*X+C (b:ℤ)

noncomputable def onClass (j q b : ℕ) : ℤ[X] := (candidate j).comp (affine q b)

theorem coordinate_shape (j : ℕ) : (coordinate j).Monic ∧ (coordinate j).natDegree=2^j := by
  induction j with
  | zero => simp [coordinate]
  | succ j ih =>
    obtain ⟨hm,hd⟩ := ih
    have hlt : (1:ℤ[X]).natDegree < (coordinate j).natDegree := by rw [hd,natDegree_one]; exact Nat.two_pow_pos _
    have add_monic : (coordinate j+1).Monic := by
      rw [Monic,leadingCoeff_add_of_degree_lt' (degree_lt_degree hlt),hm.leadingCoeff]
    refine ⟨hm.mul add_monic,?_⟩
    rw [coordinate,natDegree_mul hm.ne_zero add_monic.ne_zero,natDegree_add_eq_left_of_natDegree_lt hlt,hd,pow_succ]
    omega

theorem candidate_shape (j : ℕ) : (candidate j).natDegree = 2^j ∧ (candidate j).leadingCoeff = 3 := by
  obtain ⟨hm,hd⟩ := coordinate_shape j
  have hbase : (C 3*coordinate j).natDegree = 2^j := (natDegree_C_mul (by decide)).trans hd
  have small : (1:ℤ[X]).natDegree < (C 3*coordinate j).natDegree := by rw [hbase,natDegree_one]; exact Nat.two_pow_pos _
  constructor
  · exact (natDegree_add_eq_left_of_natDegree_lt small).trans hbase
  · unfold candidate
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree small),leadingCoeff_mul,leadingCoeff_C,hm.leadingCoeff,mul_one]

theorem coordinate_eval (j u : ℕ) : (coordinate j).eval (u:ℤ) = (g^[j] u:ℕ) := by
  induction j with
  | zero => simp [coordinate]
  | succ j ih =>
    rw [coordinate,eval_mul,eval_add,eval_one,ih,iterate_succ_apply']
    simp [g]

theorem candidate_eval (j u : ℕ) : (candidate j).eval (u:ℤ) = ((3*g^[j] u+1:ℕ):ℤ) := by
  simp [candidate,coordinate_eval]

theorem onClass_eval (j q b n : ℕ) :
    (onClass j q b).eval (n:ℤ) = ((3*g^[j] (q*n+b)+1:ℕ):ℤ) := by
  rw [onClass,eval_comp]
  change (candidate j).eval ((affine q b).eval (n:ℤ))=_
  simpa [affine] using candidate_eval j (q*n+b)

theorem g_zero (j : ℕ) : g^[j] 0=0 := by
  induction j with
  | zero => rfl
  | succ _ ih => rw [iterate_succ_apply',ih]; rfl

theorem candidate_irreducible (j : ℕ) : Irreducible (candidate j) := by
  obtain ⟨hd,hl⟩ := candidate_shape j
  have local_ok : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬(p:ℤ) ∣ (candidate j).eval (n:ℤ) := by
    intro p hp
    refine ⟨0,?_⟩
    rw [candidate_eval,g_zero]
    exact_mod_cast hp.not_dvd_one
  apply irreducible_reverse_three (by rw [hd]; exact Nat.two_pow_pos _) (primitive_of_local _ local_ok)
  · rw [candidate,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      show (Int.castRingHom (ZMod 3)) 3=0 by decide]
    simp
  · rw [hl]; decide

theorem affine_shape {q b : ℕ} (hq : 0 < q) :
    (affine q b).natDegree=1 ∧ (affine q b).leadingCoeff=(q:ℤ) := by
  have hn : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd : (C (q:ℤ)*X).natDegree=1 := (natDegree_C_mul hn).trans natDegree_X
  have small : (C (b:ℤ)).natDegree < (C (q:ℤ)*X).natDegree := by rw [natDegree_C,hd]; decide
  constructor
  · exact (natDegree_add_eq_left_of_natDegree_lt small).trans hd
  · unfold affine
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree small),leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one]

theorem onClass_degree_lead (j : ℕ) {q b : ℕ} (hq : 0 < q) :
    (onClass j q b).natDegree=2^j ∧ (onClass j q b).leadingCoeff=3*(q:ℤ)^(2^j) := by
  obtain ⟨hd,hl⟩ := candidate_shape j
  obtain ⟨ad,al⟩ := affine_shape (b:=b) hq
  simp [onClass,natDegree_comp,leadingCoeff_comp (show (affine q b).natDegree ≠ 0 by omega),hd,hl,ad,al]

theorem onClass_irreducible (j : ℕ) {q b : ℕ} (hq : 0 < q) (hp : (onClass j q b).IsPrimitive) :
    Irreducible (onClass j q b) := by
  let ψ := Int.castRingHom ℚ
  have hirr := candidate_irreducible j
  have base : Irreducible ((candidate j).map ψ) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hirr.isPrimitive (by rw [(candidate_shape j).1]; exact (Nat.two_pow_pos _).ne'))).mp hirr
  let : Invertible (q:ℚ) := invertibleOfNonzero (by exact_mod_cast hq.ne')
  let e := algEquivCMulXAddC (q:ℚ) (b:ℚ)
  have eq : (onClass j q b).map ψ = e ((candidate j).map ψ) := by
    simp [onClass,affine,e,ψ,map_comp,algEquivCMulXAddC_apply,← comp_eq_aeval]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mpr
  change Irreducible ((onClass j q b).map ψ)
  rw [eq]
  exact (MulEquiv.irreducible_iff e).mpr base

noncomputable def family (k q b : ℕ) : Finset ℤ[X] := (range k).image fun j ↦ onClass (j+1) q b

theorem divisible_coordinate {p u : ℕ} (h : p ∣ u) (j : ℕ) : p ∣ g^[j] u := by
  induction j with
  | zero => exact h
  | succ j ih => rw [iterate_succ_apply']; exact dvd_mul_of_dvd_left ih _

theorem clear_progression {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (b : ℕ) :
    ∃ x : ℕ,p ∣ q*x+b := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (q:ZMod p) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h) with h|h
    · exact hp.ne_one h
    · exact hne h
  let z : ZMod p := -(b:ZMod p)/(q:ZMod p)
  refine ⟨z.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  dsimp [z]
  field_simp
  ring

theorem class_local {k q b : ℕ} (hq : q.Prime)
    (avoid : ∀ j < k, ¬q ∣ 3*g^[j+1] b+1) (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, ∀ j < k, ¬(p:ℤ) ∣ (onClass (j+1) q b).eval (n:ℤ) := by
  by_cases eq : p=q
  · subst p
    refine ⟨0,?_⟩
    intro j hj
    rw [onClass_eval,Nat.mul_zero,zero_add]
    exact_mod_cast avoid j hj
  · obtain ⟨n,hn⟩ := clear_progression hp hq eq b
    refine ⟨n,?_⟩
    intro j hj hd
    rw [onClass_eval] at hd
    have hnat : p ∣ 3*g^[j+1] (q*n+b)+1 := by exact_mod_cast hd
    have hf : p ∣ 3*g^[j+1] (q*n+b) := dvd_mul_of_dvd_right (divisible_coordinate hn _) _
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hf).mpr hnat)

theorem schinzel_inputs {k q b : ℕ} (hq : q.Prime)
    (avoid : ∀ j < k, ¬q ∣ 3*g^[j+1] b+1) :
    (∀ f ∈ family k q b, BunyakovskyCondition f) ∧ SchinzelCondition (family k q b) := by
  have loc := class_local hq avoid
  constructor
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    have hj' := mem_range.mp hj
    have primitive := primitive_of_local (onClass (j+1) q b) (fun p hp ↦ by
      obtain ⟨n,hn⟩ := loc p hp
      exact ⟨n,hn j hj'⟩)
    obtain ⟨hd,hl⟩ := onClass_degree_lead (j+1) (b:=b) hq.pos
    have nz : onClass (j+1) q b ≠ 0 := by
      intro z; rw [z,natDegree_zero] at hd
      exact (Nat.two_pow_pos _).ne hd
    refine ⟨?_,onClass_irreducible _ hq.pos primitive,?_⟩
    · rw [degree_eq_natDegree nz,hd]
      exact_mod_cast Nat.two_pow_pos (j+1)
    · rw [hl]
      have : 0 < (q:ℤ) := by exact_mod_cast hq.pos
      positivity
  · intro p hp
    obtain ⟨n,hn⟩ := loc p hp
    refine ⟨n,?_⟩
    intro f hf
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact hn j (mem_range.mp hj)

/-- Standard Schinzel H supplies arbitrarily large seeds in each admissible
class, including progressions with modulus three. -/
theorem prime_seeds (sch : type_of% @Schinzel.schinzel_conjecture) {k q b : ℕ} (hq : q.Prime)
    (avoid : ∀ j < k, ¬q ∣ 3*g^[j+1] b+1) (B : ℕ) :
    ∃ t : ℕ,B < t ∧ t ≡ b [MOD q] ∧ ∀ j < k, (3*g^[j+1] t+1).Prime := by
  obtain ⟨hb,hs⟩ := schinzel_inputs hq avoid
  let S : Set ℕ := {n : ℕ | ∀ f ∈ family k q b, (f.eval (n:ℤ)).natAbs.Prime}
  have hinf : S.Infinite := Set.infinite_coe_iff.mp (sch (family k q b) hb hs)
  obtain ⟨n,hn,hB⟩ := hinf.exists_gt B
  have lower : n ≤ q*n+b := (Nat.le_mul_of_pos_left n hq.pos).trans (Nat.le_add_right _ _)
  refine ⟨q*n+b,hB.trans_le lower,?_,?_⟩
  · simp [Nat.ModEq,Nat.add_mod]
  · intro j hj
    have h := hn (onClass (j+1) q b) (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
    simpa only [onClass_eval,Int.natAbs_natCast] using h

theorem previous_H1 (sch : type_of% @Schinzel.schinzel_conjecture) :
    OMA.R_oeis_a401383_R2.H1 := fun _ q _ hq h ↦ prime_seeds sch hq h q

theorem conditional_solution (sch : type_of% @Schinzel.schinzel_conjecture) :
    type_of% @OMA.S_oeis_a401383.main := OMA.R_oeis_a401383_R2.of_prime_values (previous_H1 sch)

open Function OMA.S_oeis_a401383
open OMA.R_oeis_a401383_R2

theorem exact_above (sch : type_of% @Schinzel.schinzel_conjecture) (k B : ℕ) :
    ∃ n m : ℕ, B < n ∧ orbitStep^[k] (some n)=some m ∧ advance m=none := by
  obtain ⟨q,b,hq,last,avoid⟩ := terminal_modulus k
  obtain ⟨t,ht,hr,hprime⟩ := prime_seeds sch hq avoid (max B q)
  have hq' : q < t := (le_max_right _ _).trans_lt ht
  have hB : B < t := (le_max_left _ _).trans_lt ht
  have between : 3*g^[k+1] t+1 ≡ 3*g^[k+1] b+1 [MOD q] :=
    ((Nat.ModEq.refl 3).mul (iter_modEq hr (k+1))).add (Nat.ModEq.refl 1)
  have bad : q ∣ 3*g^[k+1] t+1 := (between.dvd_iff (dvd_refl q)).mpr last
  have ge : t ≤ g^[k+1] t := iter_ge _ _
  have stop : ¬ (3*g^[k+1] t+1).Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp bad with e|e
    · exact hq.ne_one e
    · omega
  refine ⟨3*t+1,3*g^[k] t+1,by omega,reaches _ _ hprime,?_⟩
  rw [iterate_succ_apply'] at stop
  change ¬ (3*(g^[k] t*(g^[k] t+1))+1).Prime at stop
  rw [advance_coordinate,if_neg stop]

theorem infinitely_exact (sch : type_of% @Schinzel.schinzel_conjecture) (k : ℕ) :
    {n : ℕ | ∃ m : ℕ,orbitStep^[k] (some n)=some m ∧ advance m=none}.Infinite := by
  intro fin
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨n,m,hn,e,t⟩ := exact_above sch k B
  exact hn.not_ge (hB (show n ∈ {n : ℕ | ∃ m : ℕ,orbitStep^[k] (some n)=some m ∧ advance m=none}
    from ⟨m,e,t⟩))

theorem none_iter (k : ℕ) : orbitStep^[k] none=none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact congrArg orbitStep ih

theorem terminal_unique {n j k x y : ℕ}
    (hx : orbitStep^[j] (some n)=some x) (sx : advance x=none)
    (hy : orbitStep^[k] (some n)=some y) (sy : advance y=none) : j=k := by
  have excl {j k x y : ℕ} (lt : j<k) (e : orbitStep^[j] (some n)=some x)
      (s : advance x=none) (late : orbitStep^[k] (some n)=some y) : False := by
    have dead : orbitStep^[j+1] (some n)=none := by
      rw [iterate_succ_apply',e]
      exact s
    rw [show k=(k-(j+1))+(j+1) by omega,iterate_add_apply,dead,none_iter] at late
    contradiction
  rcases lt_trichotomy j k with h|h|h
  · exact (excl h hx sx hy).elim
  · exact h
  · exact (excl h hy sy hx).elim

theorem live_prefix {k h n x : ℕ} (hh : h ≤ k) (e : orbitStep^[k] (some n)=some x) :
    ∃ y,orbitStep^[h] (some n)=some y := by
  cases y : orbitStep^[h] (some n) with
  | some v => exact ⟨v,rfl⟩
  | none =>
    rw [show k=(k-h)+h by omega,iterate_add_apply,y,none_iter] at e
    contradiction

theorem coordinate_of_advance {n m : ℕ} (h : advance n=some m) : ∃ u : ℕ,n=3*u+1 := by
  have hd : 3 ∣ n^2+n+1 := by
    by_contra hno
    simp [advance,hno] at h
  obtain ⟨v,hv⟩ := hd
  obtain ⟨u,hu⟩ : ∃ u : ℕ,n=3*u ∨ n=3*u+1 ∨ n=3*u+2 := ⟨n/3,by omega⟩
  rcases hu with h|h|h
  · rw [h] at hv; ring_nf at hv; omega
  · exact ⟨u,h⟩
  · rw [h] at hv; ring_nf at hv; omega

theorem primes_of_life (u k : ℕ) (live : ∃ m,orbitStep^[k] (some (3*u+1))=some m) :
    ∀ j < k,(3*g^[j+1] u+1).Prime := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨m,hm⟩ := live
    have earlier := ih (live_prefix (Nat.le_succ _) hm)
    have ek := reaches k u earlier
    rw [iterate_succ_apply',ek] at hm
    change advance (3*g^[k] u+1)=some m at hm
    rw [advance_coordinate] at hm
    have last : (3*g^[k+1] u+1).Prime := by
      rw [iterate_succ_apply']
      by_contra hn
      change ¬(3*(g^[k] u*(g^[k] u+1))+1).Prime at hn
      simp [hn] at hm
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · exact earlier _ h
    · exact last

/-- Realizing every exact length forces infinitely many simultaneous
prime values for every fixed initial string of candidate polynomials. -/
theorem necessary_prime_prefixes (target : type_of% @OMA.S_oeis_a401383.main) (h B : ℕ) :
    ∃ u : ℕ, B < u ∧ ∀ j < h,(3*g^[j+1] u+1).Prime := by
  classical
  choose n m reach stop using target
  have ni : Function.Injective n := by
    intro i j e
    have hi := reach i
    rw [e] at hi
    exact terminal_unique hi (stop i) (reach j) (stop j)
  let seq := fun i : ℕ ↦ n (i+(h+1))
  have inj : Function.Injective seq := fun i j e ↦ Nat.add_right_cancel (ni e)
  obtain ⟨_,⟨i,rfl⟩,big⟩ := (Set.infinite_range_of_injective inj).exists_gt (3*B+1)
  have run := reach (i+(h+1))
  obtain ⟨y,hy⟩ := live_prefix (show 1 ≤ i+(h+1) by omega) run
  change advance (n (i+(h+1)))=some y at hy
  obtain ⟨u,hu⟩ := coordinate_of_advance hy
  change 3*B+1 < n (i+(h+1)) at big
  rw [hu] at big run
  exact ⟨u,by omega,primes_of_life u h (live_prefix (by omega) run)⟩

end PrimeOrbit
