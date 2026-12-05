import YoungBinaryLines
import YoungOddGroup
import YoungPairing

/-! A balanced median determinant forces a perfect matching of the six exponents. -/

namespace YoungReduction

open YoungIncidence YoungBinaryLines

variable {n : ℕ}

abbrev Cycle (n : ℕ) := AddMonoidAlgebra (ZMod 2) (ZMod n)

local instance : CharP (Cycle n) 2 :=
  charP_of_injective_ringHom (algebraMap (ZMod 2) (Cycle n)).injective 2

noncomputable def term (x : ZMod n) : Cycle n := AddMonoidAlgebra.single x 1

theorem term_add (x y : ZMod n) : term (x+y) = term x * term y := by
  simp [term]

noncomputable def mirrorWord (m : Multiset (ZMod n)) : Cycle n :=
  (m.map (fun a => term a + term (1-a))).sum

theorem mirrorWord_cons (a : ZMod n) (m : Multiset (ZMod n)) :
    mirrorWord (a ::ₘ m) = (term a + term (1-a)) + mirrorWord m := by
  simp [mirrorWord]

theorem mirrorWord_coeff (m : Multiset (ZMod n)) (i : ZMod n) :
    (mirrorWord m).coeff i = (m.count i : ZMod 2) + (m.count (1-i) : ZMod 2) := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp [mirrorWord]
  | cons a m ih =>
    have swap : 1-a=i ↔ 1-i=a := by
      constructor <;> intro h <;> rw [← h] <;> abel
    rw [mirrorWord_cons]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, term,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ih, Multiset.count_cons]
    simp only [swap, eq_comm (a:=i) (b:=a)]
    split_ifs <;> push_cast <;> ring

theorem mirrorWord_sum [NeZero n] (m : Multiset (ZMod n)) :
    (∑ i, (mirrorWord m).coeff i) = 0 := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp [mirrorWord]
  | cons a m ih =>
    simp [mirrorWord_cons, term, Finsupp.single_apply, Finset.sum_add_distrib, ih,
      CharTwo.add_self_eq_zero]

noncomputable def sixOffsets (a b c u v w : ZMod n) : Multiset (ZMod n) :=
  let t := u+v+w
  offDiagonal t a v ::ₘ offDiagonal t a w ::ₘ offDiagonal t b u ::ₘ
    offDiagonal t b w ::ₘ offDiagonal t c u ::ₘ offDiagonal t c v ::ₘ 0

theorem mirrorWord_six (a b c u v w : ZMod n) :
    det (reducedLine term 1 a u) (reducedLine term 1 b v) (reducedLine term 1 c w) =
      mirrorWord (sixOffsets a b c u v w) := by
  rw [reduced_determinant term term_add]
  simp only [sixOffsets, mirrorWord_cons, mirrorTerm]
  have hz : mirrorWord (0 : Multiset (ZMod n)) = 0 := by simp [mirrorWord]
  rw [hz, add_zero]
  abel

theorem coeff_difference (f : Cycle n) :
    (fun i => ((1+term (-1))*f).coeff i) = YoungOddGroup.difference (fun i => f.coeff i) := by
  funext i
  simp [add_mul, term, YoungOddGroup.difference, add_comm]

theorem zero_word_of_product [NeZero n] (hn : Odd n) (m : Multiset (ZMod n))
    (h : ((1+term (-1))*(1+term 1)*(1+term (-1))) * mirrorWord m = 0) :
    ∀ i, (mirrorWord m).coeff i = 0 := by
  let d : Cycle n := 1+term (-1)
  have ht : term (-1 : ZMod n) * term 1 = 1 := by
    rw [← term_add, neg_add_cancel]
    rfl
  have step : term (-1 : ZMod n) * (1+term 1) = d := by
    rw [mul_add, mul_one, ht, add_comm]
  have hd : d*(d*(d*mirrorWord m)) = 0 := by
    calc
      _ = term (-1) * (((1+term (-1))*(1+term 1)*(1+term (-1)))*mirrorWord m) := by
        change d*(d*(d*mirrorWord m)) = term (-1) * ((d*(1+term 1)*d)*mirrorWord m)
        conv_lhs => lhs; rw [← step]
        ring
      _ = 0 := by rw [h, mul_zero]
  let f : ZMod n → ZMod 2 := fun i => (mirrorWord m).coeff i
  have hf : YoungOddGroup.difference (YoungOddGroup.difference (YoungOddGroup.difference f)) = 0 := by
    change YoungOddGroup.difference (YoungOddGroup.difference
      (YoungOddGroup.difference (fun i => (mirrorWord m).coeff i))) = 0
    rw [← coeff_difference, ← coeff_difference, ← coeff_difference]
    change (fun i => (d*(d*(d*mirrorWord m))).coeff i) = 0
    funext i
    simp [hd]
  exact fun i => congrFun (YoungOddGroup.cancel_three_differences hn f hf (mirrorWord_sum m)) i

theorem determinant_forces_pairing [NeZero n] (hn : Odd n) (a b c u v w : ZMod n)
    (h : det (fullLine term 1 a u) (fullLine term 1 b v) (fullLine term 1 c w) = 0) :
    YoungPairing.Pairable (fun r => 1-r) (sixOffsets a b c u v w) := by
  rw [determinant_factor term term_add, mirrorWord_six] at h
  have hc := zero_word_of_product hn _ h
  have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr
    (Nat.coprime_two_left.mpr hn)
  have hinj : Function.Injective (fun x : ZMod n => x+x) := by
    intro x y hxy
    exact hu.mul_right_inj.mp (by simpa only [two_mul] using hxy)
  apply YoungPairing.perfect_matching (σ:=fun r : ZMod n => 1-r) (fun x => sub_sub_cancel 1 x)
    (YoungPairing.reflection_unique 1 hinj) _ (by simp [sixOffsets])
  apply YoungPairing.parity_from_mirrored_coefficients
  intro i
  rw [← mirrorWord_coeff]
  exact hc i

noncomputable def integerTerm (x : ZMod n) : AddMonoidAlgebra ℤ (ZMod n) :=
  AddMonoidAlgebra.single x 1

theorem integer_balance_forces_pairing [NeZero n] (hn : Odd n) (a b c u v w : ZMod n)
    (h : det (fullLine integerTerm 1 a u) (fullLine integerTerm 1 b v)
      (fullLine integerTerm 1 c w) = 0) :
    YoungPairing.Pairable (fun r => 1-r) (sixOffsets a b c u v w) := by
  apply determinant_forces_pairing hn
  have image := congrArg (AddMonoidAlgebra.mapRingHom (ZMod n) (Int.castRingHom (ZMod 2))) h
  simpa only [det, value, join, fullLine, integerTerm, term, map_add, map_sub,
    map_mul, map_ofNat, AddMonoidAlgebra.mapRingHom_single, map_one, map_zero] using image

end YoungReduction
