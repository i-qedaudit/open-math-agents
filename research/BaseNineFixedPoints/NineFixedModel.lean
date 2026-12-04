import NineFixedNumbers

/-! The size, digit counts, existence and uniqueness of each predicted fixed integer. -/
namespace NineFixedModel
open KaprekarDigits KaprekarWidth LiftCore LiftBags LiftRegular NineTable NineFixedNumbers

theorem full_count (s c : ℕ) (j : ℤ) :
    (full s c).count j = if j=0 then s else if j=8 then s+c else if 1≤j ∧ j<8 then 2*c else 0 := by
  by_cases z : j=0
  · subst j; simp [full,core_count,Multiset.count_nsmul]
  · by_cases e : j=8
    · subst j; simp [full,core_count,Multiset.count_nsmul,Nat.add_comm]
    · simp [full,core_count,z,e]

theorem parameters {s c t d : ℕ} (h : full s c=full t d) : s=t ∧ c=d := by
  have zero := congrArg (Multiset.count (0:ℤ)) h
  have eight := congrArg (Multiset.count (8:ℤ)) h
  simp only [full_count] at zero eight
  norm_num at zero eight
  omega

theorem regular_full {s c n : ℕ} (hs : 0<s) (hc : 0<c) (hist : histogram n=full s c) : regular n := by
  unfold regular
  rw [hist]
  refine ⟨?_,?_⟩
  · intro j
    rw [full_count]
    have lim := j.isLt
    split_ifs <;> omega
  · norm_num [full_count]
    omega

theorem width {s c n : ℕ} (hist : histogram n=full s c) : (Nat.digits 9 n).length=2*s+15*c := by
  have same := congrArg Multiset.card hist
  simp [histogram,KaprekarNatural.digits,full,core,card_profile,Multiset.card_nsmul] at same
  omega

theorem representative {s c : ℕ} (hs : 0<s) (hc : 0<c) :
    ∃! n : ℕ, histogram n=full s c ∧ step 9 n=n := by
  obtain ⟨ready,fix⟩ := core_fixed hc
  obtain ⟨digits,hist,point⟩ := realize hs ready fix
  refine ⟨number s (core c),⟨hist,point⟩,?_⟩
  intro n h
  apply digits_inj
  exact (NineFixedCore.necessary (B:=8) (by decide) hs ready.1 h.1 h.2).2.2.trans digits.symm

theorem core_proper : properCore 8 (core 1) := by
  constructor
  · intro j pos lim
    rw [core_count]
    split_ifs <;> omega
  · intro d h
    have div := h 8 (by decide) (by decide)
    norm_num [core_count] at div
    exact div

theorem proper_scale {x : Bag} {c : ℕ} (pr : properCore 8 x) (shape : x=core c) : c=1 := by
  apply pr.2 c
  intro j pos lim
  rw [shape,core_count]
  split_ifs <;> simp

/-- 87654320876543211 in base nine. -/
def n17 : ℕ := 16416600735609280
def digits17 : List ℕ := [1,1,2,3,4,5,6,7,8,0,2,3,4,5,6,7,8]

theorem expansion : Nat.digits 9 n17=digits17 := by
  have val : n17=Nat.ofDigits 9 digits17 := by decide
  rw [val]
  apply Nat.digits_ofDigits _ (by decide)
  · decide
  · intro _
    change 8≠0
    decide

theorem identifies : number 1 (core 1)=n17 := by
  let u : Word := [1,1,2,2,3,3,4,4,5,5,6,6,7,7,8]
  have ord : u.Pairwise (· ≤ ·) := by decide
  have cnt : bag u=core 1 := by decide
  rw [number,word,ordered_repr ord cnt]
  decide +kernel

theorem point17 : step 9 n17=n17 ∧ primitiveProper 9 n17 := by
  obtain ⟨ready,fix⟩ := core_fixed (c:=1) (by decide)
  obtain ⟨_,hist,num⟩ := realize (s:=1) (by decide) ready fix
  rw [← identifies]
  refine ⟨num,core 1,ready.1,core_proper,?_⟩
  simpa using hist

end NineFixedModel
