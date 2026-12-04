import NineScaledRegular

/-! A regular five-cycle at width 33q+2s, with the complete set of tied cuts at its marked member. -/
namespace NineEvenFamily
open KaprekarDigits NineWidthCore NineCatalogueEdges NineCensusCuts NineArithmeticStep NineHomogeneousCore
open OddFixedFrame RegularCycleCore KaprekarCoreCuts KaprekarCutPairs

private def phases : List Row := [marked,⟨4,5,4,4,3⟩,⟨6,2,6,4,1⟩,⟨2,10,2,2,3⟩,⟨3,2,4,14,1⟩]

private theorem closed : correct phases := by decide +kernel

def witness (q s : ℕ) := NineScaledRegular.value q s phases ⟨0,by decide⟩

theorem cuts {q s n : ℕ} {r : Row} (hq : 0<q) (form : hist 8 n=outer 8 s (decode (dilate q r))) :
    digitPairs 8 n=pairs 8 (mass r) (cumulative r) := by
  rw [frame_pairs form,show (decode (dilate q r)).card=mass (dilate q r) from NineTable.card_profile ..]
  ext ⟨i,j⟩
  simp only [mem_pairs,decode_prefix,total,prefix_dilate,←Nat.mul_add,Nat.mul_right_inj hq.ne']

theorem family {q s : ℕ} (hq : 0<q) (hs : 0<s) :
    let n := witness q s
    RegularCycle 8 n ∧ hist 8 n=outer 8 s (decode (dilate q marked)) ∧
    (Nat.digits 9 n).length=33*q+2*s ∧ Function.minimalPeriod (step 9) n=5 ∧
    digitPairs 8 n={(5,7)} ∧ ¬FixedCounter.inequality 9 n ∧
    (Nat.digits 9 n).countP (fun d => decide (d≤5))=s+13*q ∧
    (Nat.digits 9 n).countP (fun d => decide (8≤d))=s+13*q := by
  let n := witness q s
  have shape : hist 8 n=outer 8 s (decode (dilate q marked)) :=
    NineScaledRegular.frame hq hs closed ⟨0,by decide⟩
  obtain ⟨cy,least⟩ := NineScaledRegular.realizes hq hs closed ⟨0,by decide⟩
  have sz : (decode (dilate q marked)).card=33*q := by
    rw [show (decode (dilate q marked)).card=mass (dilate q marked) from NineTable.card_profile ..,total]
    exact Nat.mul_comm _ _
  have width : (Nat.digits 9 n).length=s+33*q+s := by
    simpa [hist,KaprekarNatural.digits,outer,sz] using congrArg Multiset.card shape
  have pairs_eq : digitPairs 8 n={(5,7)} := (cuts hq shape).trans (by decide +kernel)
  have fail : ¬FixedCounter.inequality 9 n := by
    intro good
    have empty := (empty_iff 8 n).mpr good
    rw [pairs_eq] at empty
    simp at empty
  have low : corePrefix (decode (dilate q marked)) 5=13*q := by
    rw [decode_prefix,prefix_dilate]
    exact Nat.mul_comm _ _
  have before : corePrefix (decode (dilate q marked)) 7=20*q := by
    rw [decode_prefix,prefix_dilate]
    exact Nat.mul_comm _ _
  have sum := complement (decode (dilate q marked)) 7
  rw [sz,before] at sum
  have tail : (decode (dilate q marked)).countP (fun d => ((7:ℕ):ℤ)<d)=13*q := by omega
  have ranges := frame_ranges (i:=5) (j:=7) shape (by decide) (by decide)
  rw [low,tail] at ranges
  exact ⟨cy,shape,by dsimp only [n] at width; omega,least,pairs_eq,fail,ranges⟩

theorem phase_cuts {q s : ℕ} (hq : 0<q) (hs : 0<s) (j : ℕ) :
    digitPairs 8 ((step 9)^[j] (witness q s))=if j%5=0 then {(5,7)} else ∅ := by
  let v := NineScaledRegular.value q s phases
  have hk : 0<phases.length := by decide
  have stepTable (i : Fin phases.length) :
      step 9 (v i)=v (LiteralOrbitCertificate.residue hk (i.val+1)) := by
    rw [←succ_residue hk i]
    exact NineScaledRegular.step_value hq hs closed i
  have check (i : Fin 5) :
      pairs 8 (mass (phases.get i)) (cumulative (phases.get i))=if i.val=0 then {(5,7)} else ∅ := by
    fin_cases i <;> decide +kernel
  change digitPairs 8 ((step 9)^[j] (v (LiteralOrbitCertificate.residue hk 0)))=_
  rw [LiteralOrbitCertificate.iter_table hk _ v stepTable]
  exact (cuts hq (NineScaledRegular.frame hq hs closed _)).trans (check _)

def n68 : ℕ := 76267754440339462688071237871933954782464563413110062797007263744

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem identifies : witness 2 1=n68 := by
  unfold witness NineScaledRegular.value number digitsWord
  rw [NineWidthCore.sorted]
  decide +kernel

def digits68 : List ℕ := [1,1,1,2,2,2,2,3,3,4,4,5,5,6,6,6,6,6,6,7,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0,1,2,2,2,2,2,2,3,3,4,4,5,5,6,6,6,6,7,7,8]

theorem expansion : Nat.digits 9 n68=digits68 := by
  have v : n68=Nat.ofDigits 9 digits68 := by decide
  rw [v]
  apply Nat.digits_ofDigits _ (by decide)
  · decide
  · intro _
    change 8 ≠ 0
    decide

theorem literal :
    RegularCycle 8 n68 ∧ hist 8 n68=outer 8 1 (decode (dilate 2 marked)) ∧
    (Nat.digits 9 n68).length=68 ∧ Function.minimalPeriod (step 9) n68=5 ∧
    digitPairs 8 n68={(5,7)} ∧ ¬FixedCounter.inequality 9 n68 ∧
    (Nat.digits 9 n68).countP (fun d => decide (d≤5))=27 ∧
    (Nat.digits 9 n68).countP (fun d => decide (8≤d))=27 := by
  have h := family (q:=2) (s:=1) (by decide) (by decide)
  dsimp only at h
  rwa [identifies] at h

end NineEvenFamily
