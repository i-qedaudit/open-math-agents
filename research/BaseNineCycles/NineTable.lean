import NinePairs

/-! Six explicit digit-count transitions, including the repeated doubling step. -/
namespace NineTable
open LiftCore LiftBags NinePairs

set_option maxHeartbeats 1200000

def profile (p q r s c : ℕ) : Bag :=
  p • {1}+q • {2}+r • {3}+s • {4}+r • {5}+q • {6}+p • {7}+c • {8}

def first (q : ℕ) := profile 2 5 2 (16*q-14) (16*q-3)
def second (q : ℕ) := profile 4 5 4 (32*q-28) 3
def scale (q p : ℕ) := profile (6*p) (2*p) (6*p) (4*p) (32*q+1-32*p)
def fourth (q : ℕ) := profile 2 (12*q-2) 2 (4*q-2) (4*q-1)
def fifth (q : ℕ) := profile 3 (8*q-6) 4 (16*q-2) 1

def firstBands (q : ℕ) : List Band :=
  [⟨1,8,2⟩,⟨2,8,5⟩,⟨3,8,2⟩,⟨4,8,16*q-14⟩,⟨5,8,2⟩,⟨6,7,2⟩]

def secondBands : List Band :=
  [⟨1,8,3⟩,⟨1,7,1⟩,⟨2,7,3⟩,⟨2,6,2⟩,⟨3,6,3⟩,⟨3,5,1⟩,⟨4,5,3⟩]

def lastScaleBands (q : ℕ) : List Band :=
  [⟨1,8,1⟩,⟨1,7,6*q-1⟩,⟨2,7,1⟩,⟨2,6,2*q-1⟩,⟨3,6,1⟩,⟨3,5,6*q-1⟩,⟨4,5,1⟩]

def fourthBands (q : ℕ) : List Band :=
  [⟨1,8,2⟩,⟨2,8,4*q-3⟩,⟨2,7,2⟩,⟨2,6,8*q-1⟩,⟨3,6,2⟩,⟨4,6,4*q-3⟩,⟨4,5,1⟩]

def fifthBands (q : ℕ) : List Band :=
  [⟨1,8,1⟩,⟨1,7,2⟩,⟨2,7,1⟩,⟨2,6,8*q-7⟩,⟨3,6,1⟩,⟨3,5,3⟩,⟨4,5,1⟩]

def scaleBands (p : ℕ) : List Band :=
  [⟨1,8,6*p⟩,⟨2,8,2*p⟩,⟨3,8,6*p⟩,⟨4,8,4*p⟩,⟨5,8,6*p⟩,⟨6,8,2*p⟩,⟨7,8,6*p⟩]

-- Each band contributes to at most two of the eight digit counts.
local macro "check_counts" : tactic => `(tactic| (
  apply Multiset.ext.mpr
  intro d
  have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ (d≠1 ∧ d≠2 ∧ d≠3 ∧ d≠4 ∧ d≠5 ∧ d≠6 ∧ d≠7 ∧ d≠8) := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ <;>
    norm_num [firstBands,secondBands,lastScaleBands,fourthBands,fifthBands,scaleBands,input,result,counts,inPair,outPair,
      first,second,scale,fourth,fifth,profile,Multiset.count_nsmul,Multiset.count_singleton,
      *] <;> omega))

theorem first_next (q : ℕ) (hq : 0 < q) : ready 8 (first q) ∧ advance 8 (first q)=second q := by
  apply transition (firstBands q) 6 3
  · norm_num [firstBands,nested]
  · simp [firstBands,gaps]
  · check_counts
  · check_counts

theorem second_next (q : ℕ) (hq : 0 < q) : ready 8 (second q) ∧ advance 8 (second q)=scale q 1 := by
  apply transition secondBands 4 (32*q-31)
  · norm_num [secondBands,nested]
  · simp [secondBands,gaps]
  · check_counts
  · check_counts

theorem scale_next {p q : ℕ} (hp : 0 < p) (room : 2*p≤q) : ready 8 (scale q p) ∧ advance 8 (scale q p)=scale q (2*p) := by
  apply transition (scaleBands p) 8 (32*q+1-64*p)
  · norm_num [scaleBands,nested]
  · simp [scaleBands,gaps]
    omega
  · check_counts
  · check_counts

theorem scale_last (q : ℕ) (hq : 0 < q) : ready 8 (scale q q) ∧ advance 8 (scale q q)=fourth q := by
  apply transition (lastScaleBands q) 4 (4*q-1)
  · norm_num [lastScaleBands,nested]
  · simp [lastScaleBands,gaps]
  · check_counts
  · check_counts

theorem fourth_next (q : ℕ) (hq : 0 < q) : ready 8 (fourth q) ∧ advance 8 (fourth q)=fifth q := by
  apply transition (fourthBands q) 5 1
  · norm_num [fourthBands,nested]
  · simp [fourthBands,gaps]
  · check_counts
  · check_counts

theorem fifth_next (q : ℕ) (hq : 0 < q) : ready 8 (fifth q) ∧ advance 8 (fifth q)=first q := by
  apply transition (fifthBands q) 4 (16*q-3)
  · norm_num [fifthBands,nested]
  · simp [fifthBands,gaps]
  · check_counts
  · check_counts

theorem card_profile (p q r s c : ℕ) : (profile p q r s c).card=2*(p+q+r)+s+c := by
  simp [profile,Multiset.card_nsmul]
  omega

end NineTable
