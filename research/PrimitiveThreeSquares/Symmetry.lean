import research.PrimitiveThreeSquares.Divisors
import Mathlib

/-! Signed, ordered primitive representations and the contribution of the coordinate planes. -/

namespace ThreeSquareSymmetry
open ThreeSquareContent OMA.S_oeis_a223734

abbrev ZT := ℤ × ℤ × ℤ
def magnitude (t : ZT) : T := (t.1.natAbs,t.2.1.natAbs,t.2.2.natAbs)
def signed (n : ℕ) : Set ZT :=
  {t | value (magnitude t)=n ∧ content (magnitude t)=1}
def nonzeroSigned (n : ℕ) : Set ZT :=
  {t | t ∈ signed n ∧ 0<t.1.natAbs ∧ 0<t.2.1.natAbs ∧ 0<t.2.2.natAbs}

theorem signed_iff (n : ℕ) (t : ZT) :
    t ∈ signed n ↔ t.1^2+t.2.1^2+t.2.2^2=(n:ℤ) ∧
      t.1.natAbs.gcd (t.2.1.natAbs.gcd t.2.2.natAbs)=1 := by
  change (_=n ∧ _=1) ↔ (_=_ ∧ _=1)
  apply and_congr_left
  intro _
  change t.1.natAbs^2+t.2.1.natAbs^2+t.2.2.natAbs^2=n ↔ _
  rw [←Nat.cast_inj (R:=ℤ)]
  push_cast
  simp only [sq_abs]

def permutations (t : T) : Finset T :=
  let (a,b,c):=t
  {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}

def signs (a : ℕ) : Finset ℤ := {↑a,-(a:ℤ)}
def signChoices (t : T) : Finset ZT := signs t.1 ×ˢ (signs t.2.1 ×ˢ signs t.2.2)
def orbit (t : T) : Finset ZT := (permutations t).biUnion signChoices

theorem sign_member (x : ℤ) : x ∈ signs x.natAbs := by
  simp only [signs,Finset.mem_insert,Finset.mem_singleton,Int.natCast_natAbs]
  rcases le_total 0 x with h|h
  · exact Or.inl (abs_of_nonneg h).symm
  · exact Or.inr (by rw [abs_of_nonpos h,neg_neg])

theorem signed_choices_member (t : ZT) : t ∈ signChoices (magnitude t) :=
  Finset.mem_product.mpr ⟨sign_member _,Finset.mem_product.mpr ⟨sign_member _,sign_member _⟩⟩

theorem orbit_card (t : T) : (orbit t).card ≤ 48 := by
  have hsign (a : ℕ) : (signs a).card≤2 := Finset.card_le_two
  have hchoices (u : T) : (signChoices u).card≤8 := by
    simp only [signChoices,Finset.card_product]
    exact Nat.mul_le_mul (hsign _) (Nat.mul_le_mul (hsign _) (hsign _))
  have hp : (permutations t).card≤6 := Finset.card_le_six
  exact (Finset.card_biUnion_le_card_mul (permutations t) signChoices 8 (fun u _ ↦ hchoices u)).trans
    (Nat.mul_le_mul_right 8 hp)

theorem sort_abs {n a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hw : a^2+b^2+c^2=n) (hg : a.gcd (b.gcd c)=1) :
    ∃ u ∈ reps n, (a,b,c) ∈ permutations u := by
  by_cases ab : a≤b
  · by_cases bc : b≤c
    · refine ⟨(a,b,c),(mem_primitive _ _).mpr ⟨⟨ha,ab,bc⟩,hw,hg⟩,?_⟩
      simp [permutations]
    · by_cases ac : a≤c
      · refine ⟨(a,c,b),(mem_primitive _ _).mpr ⟨⟨ha,ac,by dsimp; omega⟩,?_,?_⟩,?_⟩
        all_goals first | simpa only [value,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hw | simpa only [content,Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using hg | simp [permutations]
      · refine ⟨(c,a,b),(mem_primitive _ _).mpr ⟨⟨hc,by dsimp; omega,ab⟩,?_,?_⟩,?_⟩
        all_goals first | simpa only [value,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hw | simpa only [content,Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using hg | simp [permutations]
  · by_cases ac : a≤c
    · refine ⟨(b,a,c),(mem_primitive _ _).mpr ⟨⟨hb,by dsimp; omega,ac⟩,?_,?_⟩,?_⟩
      all_goals first | simpa only [value,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hw | simpa only [content,Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using hg | simp [permutations]
    · by_cases bc : b≤c
      · refine ⟨(b,c,a),(mem_primitive _ _).mpr ⟨⟨hb,bc,by dsimp; omega⟩,?_,?_⟩,?_⟩
        all_goals first | simpa only [value,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hw | simpa only [content,Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using hg | simp [permutations]
      · refine ⟨(c,b,a),(mem_primitive _ _).mpr ⟨⟨hc,by dsimp; omega,by dsimp; omega⟩,?_,?_⟩,?_⟩
        all_goals first | simpa only [value,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hw | simpa only [content,Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using hg | simp [permutations]

theorem rep_finite (n : ℕ) : (reps n).Finite :=
  (raw_finite n).subset fun t ht ↦
    ⟨((mem_primitive n t).mp ht).1,((mem_primitive n t).mp ht).2.1⟩

theorem nonzero_bound (n : ℕ) : (nonzeroSigned n).ncard ≤ 48*(reps n).ncard := by
  classical
  let r := (rep_finite n).toFinset
  have cover : nonzeroSigned n ⊆ (↑(r.biUnion orbit) : Set ZT) := by
    intro t ht
    obtain ⟨⟨hw,hg⟩,ha,hb,hc⟩ := ht
    obtain ⟨u,hu,perm⟩ := sort_abs ha hb hc hw hg
    exact Finset.mem_biUnion.mpr ⟨u,(Set.Finite.mem_toFinset _).mpr hu,
      Finset.mem_biUnion.mpr ⟨magnitude t,perm,signed_choices_member t⟩⟩
  calc
    _ ≤ (↑(r.biUnion orbit) : Set ZT).ncard := Set.ncard_le_ncard cover (r.biUnion orbit).finite_toSet
    _ = (r.biUnion orbit).card := Set.ncard_coe_finset _
    _ ≤ r.card*48 := Finset.card_biUnion_le_card_mul r orbit 48 fun u _ ↦ orbit_card u
    _ = _ := by simp [r,Nat.mul_comm,Set.ncard_eq_toFinset_card (reps n) (rep_finite n)]

theorem sq_mod_four (a : ℕ) : a^2%4=0 ∨ a^2%4=1 := by
  rw [Nat.pow_mod]
  have bound := Nat.mod_lt a (by decide : 0<4)
  interval_cases a%4 <;> decide

theorem two_squares_mod_four (a b : ℕ) : (a^2+b^2)%4 ≠ 3 := by
  rw [Nat.add_mod]
  rcases sq_mod_four a with h|h <;> rcases sq_mod_four b with k|k <;> rw [h,k] <;> decide

theorem no_zero_at_three_mod_four {n : ℕ} (hn : n%4=3) : signed n=nonzeroSigned n := by
  ext t
  constructor
  · intro ht
    have hw := ht.1
    change t.1.natAbs^2+t.2.1.natAbs^2+t.2.2.natAbs^2=n at hw
    refine ⟨ht,?_,?_,?_⟩ <;> by_contra! hz
    · rw [Nat.eq_zero_of_le_zero hz] at hw
      simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add] at hw
      exact two_squares_mod_four _ _ (hw.symm ▸ hn)
    · rw [Nat.eq_zero_of_le_zero hz] at hw
      simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at hw
      exact two_squares_mod_four _ _ (hw.symm ▸ hn)
    · rw [Nat.eq_zero_of_le_zero hz] at hw
      simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at hw
      exact two_squares_mod_four _ _ (hw.symm ▸ hn)
  · exact fun h ↦ h.1

theorem at_most_144 {n : ℕ} (hn : n%4=3) (term : IsTerm n) : (signed n).ncard≤144 := by
  have count : (reps n).ncard=3 := congrArg ENat.toNat term.2
  rw [no_zero_at_three_mod_four hn]
  simpa [count] using nonzero_bound n

end ThreeSquareSymmetry
