import TwentyOneFixedInequality

/-! The cumulative inequality for regular fixed points is a lower-half interval-sum test. -/
namespace OddFixedPrefix
open KaprekarDigits OddFixedConsequences DyadicFixedNatural TripleFixedView
open TwentyOneFixedInequality

theorem mono (k : ℕ → ℕ) : Monotone (prefixMass k) :=
  monotone_nat_of_le_succ (fun j => by rw [prefixMass]; omega)

theorem reverse_mass {B c : ℕ} {k : ℕ → ℕ} (endval : k B=k 0+c)
    (sym : ∀ j : ℕ, 0 < j → j < B → k (B-j)=k j) :
    ∀ i : ℕ, i < B → prefixMass (fun j => k (B-j)) i=prefixMass k i+c := by
  intro i
  induction i with
  | zero => simpa [prefixMass] using fun _ : 0 < B => endval
  | succ i ih =>
    intro hi
    rw [prefixMass,prefixMass,ih (by omega),sym (i+1) (by omega) hi]
    omega

/-- A prefix through i and a disjoint suffix starting at u have the same mass. -/
def tie (B : ℕ) (k : ℕ → ℕ) (i u : ℕ) :=
  i < u ∧ u ≤ B ∧ prefixMass k i=prefixMass (fun j => k (B-j)) (B-u)

theorem no_ties (B : ℕ) (k : ℕ → ℕ) : inequality B k ↔ ∀ i u : ℕ, ¬tie B k i u := by
  constructor
  · intro ok i u h
    exact ok i u h.1 h.2.1 h.2.2
  · intro none i u ord lim equal
    exact none i u ⟨ord,lim,equal⟩

/-- The left endpoint and the reflected right endpoint identify the tied lower interval. -/
theorem tie_iff {m c : ℕ} (hm : 0 < m) (hc : 0 < c) {k : ℕ → ℕ}
    (endval : k (2*m)=k 0+c) (sym : ∀ j : ℕ, 0 < j → j < 2*m → k (2*m-j)=k j)
    (middle : c < k m) (i u : ℕ) :
    tie (2*m) k i u ↔ ∃ h : ℕ, h < i ∧ i < m ∧ u=2*m-h ∧ prefixMass k i=prefixMass k h+c := by
  constructor
  · rintro ⟨it,tb,eq⟩
    let h := 2*m-u
    have hb : h < 2*m := by dsimp [h]; omega
    change prefixMass k i=prefixMass (fun j => k (2*m-j)) h at eq
    rw [reverse_mass endval sym h hb] at eq
    have hi : h < i := by
      by_contra! ih
      have le := mono k ih
      omega
    refine ⟨h,hi,?_,by dsimp [h]; omega,eq⟩
    by_contra! im
    have hp : h ≤ m-1 := by dsimp [h]; omega
    have p := mono k hp
    have q := mono k im
    have center : prefixMass k m=prefixMass k (m-1)+k m := by
      conv_lhs => rw [show m=m-1+1 by omega,prefixMass]
      rw [show m-1+1=m by omega]
    omega
  · rintro ⟨h,hi,im,rfl,eq⟩
    refine ⟨by omega,by omega,?_⟩
    rwa [show 2*m-(2*m-h)=h by omega,reverse_mass endval sym h (by omega)]

theorem lower_iff {m c : ℕ} (hm : 0 < m) (hc : 0 < c) {k : ℕ → ℕ}
    (endval : k (2*m)=k 0+c) (sym : ∀ j : ℕ, 0 < j → j < 2*m → k (2*m-j)=k j)
    (middle : c < k m) :
    inequality (2*m) k ↔ ∀ h i : ℕ, h < i → i < m → prefixMass k i≠prefixMass k h+c := by
  rw [no_ties]
  constructor
  · intro none h i hi im eq
    exact none i (2*m-h) ((tie_iff hm hc endval sym middle _ _).mpr ⟨h,hi,im,rfl,eq⟩)
  · intro low i u hit
    obtain ⟨h,hi,im,_,eq⟩ := (tie_iff hm hc endval sym middle _ _).mp hit
    exact low h i hi im eq

theorem single_tie {m c : ℕ} (hm : 0 < m) (hc : 0 < c) {k : ℕ → ℕ}
    (endval : k (2*m)=k 0+c) (sym : ∀ j : ℕ, 0 < j → j < 2*m → k (2*m-j)=k j)
    (middle : c < k m) (tall : ∀ j : ℕ, 0 < j → j < m → c ≤ k j) (i u : ℕ) :
    tie (2*m) k i u ↔ 0 < i ∧ i < m ∧ u=2*m-(i-1) ∧ k i=c := by
  rw [tie_iff hm hc endval sym middle]
  constructor
  · rintro ⟨h,hi,im,ut,eq⟩
    have one : i=h+1 := by
      by_contra ne
      have le : prefixMass k h+k (h+1)+k (h+2) ≤ prefixMass k i := mono k (show h+2 ≤ i by omega)
      have := tall (h+1) (by omega) (by omega)
      have := tall (h+2) (by omega) (by omega)
      omega
    subst i
    exact ⟨by omega,im,by simpa using ut,Nat.add_left_cancel eq⟩
  · rintro ⟨ip,im,rfl,ki⟩
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
    exact ⟨h,by omega,im,by simp,congrArg (prefixMass k h+·) ki⟩

theorem fixed_lower {m n : ℕ} (hm : 0 < m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n) :
    let k := count (2*m) n
    let c := excess (2*m) n
    inequality (2*m) k ↔ ∀ h i : ℕ, h < i → i < m → prefixMass k i≠prefixMass k h+c := by
  let k := count (2*m) n
  let c := excess (2*m) n
  have lt : k 0 < k (2*m) := reg.2
  have defc : c=k (2*m)-k 0 := rfl
  have mid : k m=2*c := (rules hm reg fix).central
  exact lower_iff hm (by omega) (show k (2*m)=k 0+c by omega)
    (fun _ lo hi => symmetric hm reg fix lo hi) (show c < k m by omega)

theorem adjacent {m c : ℕ} {k : ℕ → ℕ}
    (cover : ∀ j : ℕ, 0 < j → j+1 < m → c ≤ k j+k (j+1)) :
    (∀ h i : ℕ, h < i → i < m → prefixMass k i≠prefixMass k h+c) ↔
    (∀ i : ℕ, 0 < i → i < m → k i≠c) ∧
    (∀ i : ℕ, 0 < i → i+1 < m → k i+k (i+1)≠c) := by
  constructor
  · intro intervals
    constructor
    · intro i ip im eq
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
      exact intervals j (j+1) (by omega) im (congrArg (prefixMass k j+·) eq)
    · intro i ip im eq
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
      apply intervals j (j+1+1) (by omega) im
      rw [prefixMass,prefixMass,Nat.add_assoc,eq]
  · rintro ⟨single,pair⟩ h i hi im eq
    by_cases one : i=h+1
    · subst i
      exact single (h+1) (by omega) im (Nat.add_left_cancel eq)
    · have next : h+2 ≤ i := by omega
      have high := cover (h+1) (by omega) (by omega)
      have ne := pair (h+1) (by omega) (by omega)
      have le : prefixMass k h+k (h+1)+k (h+1+1) ≤ prefixMass k i := mono k next
      omega

theorem strict_pairs {m c : ℕ} {k : ℕ → ℕ}
    (pairs : ∀ j : ℕ, 0 < j → j+1 < m → c < k j+k (j+1)) :
    (∀ h i : ℕ, h < i → i < m → prefixMass k i≠prefixMass k h+c) ↔
    ∀ i : ℕ, 0 < i → i < m → k i≠c := by
  rw [adjacent (fun j lo hi => (pairs j lo hi).le)]
  exact ⟨And.left,fun h => ⟨h,fun j lo hi => (pairs j lo hi).ne'⟩⟩

end OddFixedPrefix
