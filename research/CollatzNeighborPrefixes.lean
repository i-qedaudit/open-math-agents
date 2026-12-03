import OMAStatements.S_oeis_a400487
import Mathlib

/-!
# Finite prefix certificates for Wu's Collatz stopping-time conjecture

A center and a neighbor share their first visit to 1 precisely when the
center terminates and their ordinary paths meet on the same clock before
either first visits 1. To test the meeting condition, track the endpoint and
the number of odd moves along d accelerated Collatz steps. A match in both
coordinates lifts to all translates by 2^d, with the same ordinary clock.

The certified fraction increases with d. At depth 16, 41060 of the 65536
residue classes have a neighbor meeting within the first 32 ordinary steps
once the starting values exceed the explicit finite threshold. The bound on
missed centers shows that finite prefix proportions approaching one would
prove the synchronization-density half of Wu's conjecture. Termination at
density one and convergence of the certificate proportions to one remain open.

The original stopping-time convention and sequence are in the OMA statement
module imported above. Jia-Bang Wu's 1992 question is recorded at
https://oeis.org/A400487 and https://doi.org/10.13245/j.hust.1992.05.030.
Credit: @i-qedaudit
-/

namespace CollatzNeighbors

open OMA.S_oeis_a400487 Function

/-- Once two orbits meet on the same clock, their later states agree. -/
theorem after_meeting {α : Type*} {f : α → α} {a b : α} {j t : ℕ}
    (h : f^[j] a = f^[j] b) (ht : j ≤ t) : f^[t] a = f^[t] b := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Function.iterate_add_apply, h]

/-- Termination on one side of a meeting transfers the exact first visit
provided neither orbit visited the target before meeting. -/
theorem first_hits_iff (a b : ℕ) :
    (∃ t, StopsAt a t ∧ StopsAt b t) ↔
      (∃ t, step^[t] a = 1) ∧ ∃ j, step^[j] a = step^[j] b ∧
        (∀ i < j, step^[i] a ≠ 1) ∧ (∀ i < j, step^[i] b ≠ 1) := by
  classical
  constructor
  · rintro ⟨t,ha,hb⟩
    refine ⟨⟨t,ha.1⟩, t, ha.1.trans hb.1.symm, ?_, ?_⟩
    · exact fun i hi he ↦ hi.not_ge (ha.2 he)
    · exact fun i hi he ↦ hi.not_ge (hb.2 he)
  · rintro ⟨h, j, he, hsa, hsb⟩
    let t := Nat.find h
    have ha : StopsAt a t := ⟨Nat.find_spec h, fun _ hv ↦ Nat.find_min' h hv⟩
    have hle : j ≤ t := by
      by_contra! hlt
      exact hsa t hlt ha.1
    have hbt : step^[t] b = 1 := (after_meeting he hle).symm.trans ha.1
    refine ⟨t,ha,hbt,?_⟩
    intro i hi
    rcases lt_or_ge i j with hij | hji
    · exact (hsb i hij hi).elim
    · exact ha.2 ((after_meeting he hji).trans hi)

def halfStep (n : ℕ) : ℕ := if n%2=0 then n/2 else (3*n+1)/2

/-- Endpoint and number of odd moves after d accelerated Collatz steps. -/
def orbitData : ℕ → ℕ → ℕ × ℕ
  | 0,k => (k,0)
  | d+1,k =>
    let p := orbitData d (halfStep k)
    (p.1,p.2+k%2)

theorem half_lift (k t : ℕ) : halfStep (2*t+k) = 3^(k%2)*t+halfStep k := by
  have h : (2*t+k)%2 = k%2 := by omega
  by_cases he : k%2=0
  · simp only [halfStep,h,he,if_pos,pow_zero,one_mul]
    omega
  · have h1 : k%2=1 := by omega
    simp [halfStep,h,h1]
    omega

theorem prefix_lift (d k q : ℕ) :
    orbitData d (2^d*q+k) = (3^(orbitData d k).2*q+(orbitData d k).1,(orbitData d k).2) := by
  induction d generalizing k q with
  | zero => simp [orbitData]
  | succ d ih =>
    have split : 2^(d+1)*q+k = 2*(2^d*q)+k := by ring
    have hmod : (2^(d+1)*q+k)%2 = k%2 := by rw [split]; omega
    have hhalf : halfStep (2^(d+1)*q+k) = 2^d*(3^(k%2)*q)+halfStep k := by
      rw [split,half_lift]
      ring
    simp only [orbitData]
    rw [hhalf, ih, hmod]
    simp [pow_add, mul_assoc]

theorem half_clock (k : ℕ) : step^[1+k%2] k = halfStep k := by
  by_cases h : k%2=0
  · simp [h,halfStep,step]
  · have h1 : k%2=1 := by omega
    have hé : (3*k+1)%2=0 := by omega
    simp [h1,halfStep,step,Function.iterate_succ_apply,hé]

theorem prefix_clock (d k : ℕ) : step^[d+(orbitData d k).2] k = (orbitData d k).1 := by
  induction d generalizing k with
  | zero => simp [orbitData]
  | succ d ih =>
    change step^[d+1+((orbitData d (halfStep k)).2+k%2)] k = (orbitData d (halfStep k)).1
    rw [show d+1+((orbitData d (halfStep k)).2+k%2) =
      (d+(orbitData d (halfStep k)).2)+(1+k%2) by omega, iterate_add_apply, half_clock, ih]


theorem odd_moves_le (d k : ℕ) : (orbitData d k).2 ≤ d := by
  induction d generalizing k with
  | zero => simp [orbitData]
  | succ d ih =>
    change (orbitData d (halfStep k)).2 + k%2 ≤ d+1
    have := ih (halfStep k)
    omega

/-- A first visit at ordinary time i must start at or below 2^i. -/
theorem start_bound {i k : ℕ} (h : step^[i] k=1) : k ≤ 2^i := by
  induction i generalizing k with
  | zero => simpa using h.le
  | succ i ih =>
    rw [iterate_succ_apply] at h
    have hk : k ≤ 2*step k := by
      unfold step
      split_ifs <;> omega
    have v := ih h
    rw [pow_succ]
    omega

theorem lift_meeting {d a b q : ℕ} (hab : orbitData d a = orbitData d b)
    (ha : 2^(2*d) < 2^d*q+a) (hb : 2^(2*d) < 2^d*q+b) :
    ∃ j ≤ 2*d, step^[j] (2^d*q+a) = step^[j] (2^d*q+b) ∧
      (∀ i<j, step^[i] (2^d*q+a) ≠ 1) ∧ (∀ i<j, step^[i] (2^d*q+b) ≠ 1) := by
  have he : orbitData d (2^d*q+a)=orbitData d (2^d*q+b) := by
    rw [prefix_lift, prefix_lift, hab]
  let j := d+(orbitData d (2^d*q+a)).2
  have hj : j ≤ 2*d := by dsimp [j]; have := odd_moves_le d (2^d*q+a); omega
  have safe (s : ℕ) (hs : 2^(2*d)<s) : ∀ i<j, step^[i] s≠1 := by
    intro i hi h
    exact hs.not_ge ((start_bound h).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨j,hj,?_,safe _ ha,safe _ hb⟩
  calc
    _ = (orbitData d (2^d*q+a)).1 := prefix_clock _ _
    _ = (orbitData d (2^d*q+b)).1 := congrArg Prod.fst he
    _ = _ := by simpa only [j,he] using (prefix_clock d (2^d*q+b)).symm

def certified (d : ℕ) : Finset ℕ := (Finset.Icc 1 (2^d)).filter fun r ↦
  orbitData d r = orbitData d (r-1) ∨ orbitData d r = orbitData d (r+1)

/-- Each certified residue gives the required safe meeting throughout its
arithmetic progression as soon as the smaller neighboring start exceeds 2^(2d). -/
theorem certified_progression {d r q : ℕ} (hr : r ∈ certified d)
    (hbig : 2^(2*d)+1 < 2^d*q+r) :
    ∃ b : ℕ, (b=2^d*q+r-1 ∨ b=2^d*q+r+1) ∧
      ∃ j ≤ 2*d, step^[j] (2^d*q+r) = step^[j] b ∧
        (∀ i<j, step^[i] (2^d*q+r)≠1) ∧ (∀ i<j, step^[i] b≠1) := by
  obtain ⟨hR, hm|hp⟩ := Finset.mem_filter.mp hr
  · have hr1 := (Finset.mem_Icc.mp hR).1
    refine ⟨2^d*q+(r-1),Or.inl (by omega),?_⟩
    exact lift_meeting hm (by omega) (by omega)
  · refine ⟨2^d*q+(r+1),Or.inr (by omega),?_⟩
    exact lift_meeting hp (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem depth_twelve : (certified 12).card = 2477 := by decide +kernel

open Finset

theorem append_half_step (d k : ℕ) : orbitData (d+1) k =
    (halfStep (orbitData d k).1, (orbitData d k).2 + (orbitData d k).1 % 2) := by
  induction d generalizing k with
  | zero => simp [orbitData]
  | succ d ih =>
    change ((orbitData (d+1) (halfStep k)).1, (orbitData (d+1) (halfStep k)).2+k%2) = _
    rw [ih]
    simp only [orbitData]
    congr 1
    omega

theorem extend_equal {d a b : ℕ} (h : orbitData d a = orbitData d b) :
    orbitData (d+1) a = orbitData (d+1) b := by rw [append_half_step,append_half_step,h]

theorem shifted_equal {d a b : ℕ} (h : orbitData d a = orbitData d b) :
    orbitData d (2^d+a) = orbitData d (2^d+b) := by
  have ha := prefix_lift d a 1
  have hb := prefix_lift d b 1
  simp only [mul_one,h] at ha hb
  exact ha.trans hb.symm

theorem residues_double {d r : ℕ} (hr : r ∈ certified d) :
    r ∈ certified (d+1) ∧ 2^d+r ∈ certified (d+1) := by
  obtain ⟨hrange,hmeet⟩ := mem_filter.mp hr
  obtain ⟨hl,hu⟩ := mem_Icc.mp hrange
  have bound : 2^(d+1) = 2^d*2 := pow_succ _ _
  constructor
  · apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨hl,by omega⟩,hmeet.imp extend_equal extend_equal⟩
  · apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩
    rcases hmeet with h | h
    · left
      have h' := extend_equal (shifted_equal h)
      rwa [show 2^d + (r-1) = 2^d+r-1 by omega] at h'
    · right
      have h' := extend_equal (shifted_equal h)
      simpa [Nat.add_assoc] using h'

theorem twice_card_le (d : ℕ) : 2*(certified d).card ≤ (certified (d+1)).card := by
  let T := (certified d).image (fun r ↦ 2^d+r)
  have dj : Disjoint (certified d) T := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    have hhi := (mem_Icc.mp (mem_filter.mp hx).1).2
    have hlo := (mem_Icc.mp (mem_filter.mp hr).1).1
    omega
  have sub : certified d ∪ T ⊆ certified (d+1) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (residues_double h).1
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      exact (residues_double hr).2
  have doubled := card_le_card sub
  have ct : T.card = (certified d).card := card_image_of_injective _ (fun x y h ↦ by
    change 2^d+x=2^d+y at h
    omega)
  rw [card_union_of_disjoint dj,ct] at doubled
  omega

theorem proportion_monotone : Monotone (fun d : ℕ ↦ ((certified d).card : ℝ)/(2:ℝ)^d) := by
  apply monotone_nat_of_le_succ
  intro d
  have h : 2*((certified d).card : ℝ) ≤ ((certified (d+1)).card : ℝ) := by
    exact_mod_cast twice_card_le d
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^d)]

theorem proportion_le_one (d : ℕ) : ((certified d).card : ℝ)/(2:ℝ)^d ≤ 1 := by
  have h := card_filter_le (Icc 1 (2^d))
    (fun r ↦ orbitData d r = orbitData d (r-1) ∨ orbitData d r = orbitData d (r+1))
  have bound : (certified d).card ≤ 2^d := by simpa [certified,Nat.card_Icc] using h
  apply (div_le_iff₀ (by positivity)).mpr
  simpa using (show ((certified d).card : ℝ) ≤ (2:ℝ)^d by exact_mod_cast bound)

open Finset

/-- Disjoint full blocks give an explicit number of centers with safe
meetings. The count holds even if some of their Collatz orbits diverge. -/
theorem many_centers_in_blocks (d start L : ℕ) (hstart : 2^(2*d)+2 ≤ 2^d*start) :
    ∃ S : Finset ℕ, S ⊆ Icc (2^d*start+1) (2^d*(start+L)) ∧
      S.card = L*(certified d).card ∧
      ∀ k ∈ S, ∃ b : ℕ, (b=k-1 ∨ b=k+1) ∧ ∃ j ≤ 2*d,
        OMA.S_oeis_a400487.step^[j] k = OMA.S_oeis_a400487.step^[j] b ∧
        (∀ i<j, OMA.S_oeis_a400487.step^[i] k ≠ 1) ∧
        (∀ i<j, OMA.S_oeis_a400487.step^[i] b ≠ 1) := by
  let M := 2^d
  let boxes := Ico start (start+L) ×ˢ certified d
  let idx (p : ℕ × ℕ) := M*p.1+p.2
  have range_bounds {r : ℕ} (h : r ∈ certified d) : 1 ≤ r ∧ r ≤ M :=
    mem_Icc.mp (mem_filter.mp h).1
  have bounds {p : ℕ × ℕ} (hp : p ∈ boxes) :
      M*start+1 ≤ idx p ∧ idx p ≤ M*(start+L) := by
    obtain ⟨hq,hr⟩ := mem_product.mp hp
    obtain ⟨hq1,hq2⟩ := mem_Ico.mp hq
    obtain ⟨hr1,hr2⟩ := range_bounds hr
    have l := Nat.mul_le_mul_left M hq1
    have u := Nat.mul_le_mul_left M (show p.1+1 ≤ start+L from hq2)
    rw [Nat.mul_succ] at u
    dsimp [idx]
    omega
  have inj : Set.InjOn idx boxes := by
    rintro ⟨q,r⟩ h₁ ⟨t,s⟩ h₂ he
    obtain ⟨hr1,hr2⟩ := range_bounds (mem_product.mp h₁).2
    obtain ⟨hs1,hs2⟩ := range_bounds (mem_product.mp h₂).2
    change M*q+r=M*t+s at he
    have htq : q=t := by
      rcases lt_trichotomy q t with ht | ht | ht
      · have h := Nat.mul_le_mul_left M (show q+1 ≤ t from ht)
        rw [Nat.mul_succ] at h
        omega
      · exact ht
      · have h := Nat.mul_le_mul_left M (show t+1 ≤ q from ht)
        rw [Nat.mul_succ] at h
        omega
    subst t
    congr 1
    omega
  refine ⟨boxes.image idx, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr (bounds hp)
  · rw [Finset.card_image_iff.mpr inj]
    simp [boxes,Nat.card_Ico]
  · intro k hk
    obtain ⟨⟨q,r⟩,hp,rfl⟩ := mem_image.mp hk
    have h := (bounds hp).1
    exact certified_progression (mem_product.mp hp).2 (by change _ < idx (q,r); dsimp [M] at h; omega)

open Finset Filter OMA.S_oeis_a400487
open scoped Classical Topology

def meets (k : ℕ) : Prop := ∃ b : ℕ, (b=k-1 ∨ b=k+1) ∧ ∃ j : ℕ,
  step^[j] k=step^[j] b ∧ (∀ i<j, step^[i] k≠1) ∧ (∀ i<j, step^[i] b≠1)

noncomputable def missed (N : ℕ) : ℕ := ((Ico 1 N).filter fun k ↦ ¬meets k).card

/-- A finite-depth estimate for Wu's nonmeeting exception set in every
dyadic interval, with an explicit endpoint correction. -/
theorem missed_bound (d t : ℕ) :
    missed (2^(d+t)) + 2^t*(certified d).card ≤ 2^(d+t) + (2^(2*d)+3)*(certified d).card := by
  let M := 2^d
  let Q := 2^t
  let A := 2^(2*d)+2
  let L := Q-(A+1)
  let U := Ico 1 (M*Q)
  let bad := U.filter fun k ↦ ¬meets k
  have hM : 0 < M := Nat.two_pow_pos _
  have hb : bad.card ≤ M*Q := (card_filter_le _ _).trans (by simp [U,Nat.card_Ico])
  have bound : bad.card + L*(certified d).card ≤ M*Q := by
    by_cases h : A+1 ≤ Q
    · have start : 2^(2*d)+2 ≤ 2^d*A := by
        have h := Nat.mul_le_mul_right A (show 1 ≤ M from hM)
        simpa [M,A] using h
      obtain ⟨S,hs,size,good⟩ := many_centers_in_blocks d A L start
      have ends : M*(A+L) < M*Q := Nat.mul_lt_mul_of_pos_left (by dsimp [L]; omega) hM
      have inside : S ⊆ U := by
        intro k hk
        obtain ⟨lo,hi⟩ := mem_Icc.mp (hs hk)
        apply mem_Ico.mpr
        exact ⟨by omega,hi.trans_lt ends⟩
      have dj : Disjoint bad S := by
        apply disjoint_left.mpr
        intro k hk hs'
        obtain ⟨b,hn,j,_,hj,h₁,h₂⟩ := good k hs'
        exact (mem_filter.mp hk).2 ⟨b,hn,j,hj,h₁,h₂⟩
      have all : bad ∪ S ⊆ U := union_subset (filter_subset _ _) inside
      have hcard := card_le_card all
      rw [card_union_of_disjoint dj,size] at hcard
      exact hcard.trans (by simp [U,Nat.card_Ico])
    · have : L=0 := by dsimp [L]; omega
      simpa [this] using hb
  have enlarge := Nat.mul_le_mul_right (certified d).card (show Q ≤ L+(A+1) by dsimp [L]; omega)
  rw [Nat.add_mul] at enlarge
  rw [pow_add]
  change bad.card + Q*(certified d).card ≤ M*Q+(A+1)*(certified d).card
  omega

/-- If the certified finite residue proportions approach one, the
density-zero synchronization condition in the reduction follows. -/
theorem rare_misses_of_finite_sieves
    (hit : ∀ δ : ℝ, 0<δ → ∃ d : ℕ, (1-δ)*(2:ℝ)^d < (certified d).card) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, (missed (2^n):ℝ) < ε*((2:ℝ)^n-1) := by
  intro ε he
  obtain ⟨d,hd⟩ := hit (ε/2) (by positivity)
  let C : ℝ := (2^(2*d)+3 : ℕ)
  let R : ℝ := (certified d).card
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(C*R+ε)/ε)
  filter_upwards [eventually_ge_atTop (max d K)] with n hn
  have hdn : d ≤ n := (le_max_left _ _).trans hn
  let t := n-d
  have de : d+t=n := by dsimp [t]; omega
  have hnK : (K:ℝ) ≤ (2:ℝ)^n := by
    exact_mod_cast ((le_max_right d K).trans hn).trans (Nat.lt_two_pow_self.le)
  have hlarge := (div_lt_iff₀ he).mp (hK.trans_le hnK)
  have hnat := missed_bound d t
  rw [de] at hnat
  have hb : (missed (2^n):ℝ) + (2:ℝ)^t*R ≤ (2:ℝ)^n + C*R := by
    dsimp [C,R]
    exact_mod_cast hnat
  have low := mul_lt_mul_of_pos_right hd (by positivity : 0 < (2:ℝ)^t)
  have power : (2:ℝ)^d*(2:ℝ)^t = (2:ℝ)^n := by rw [← pow_add,de]
  change (1-ε/2)*(2:ℝ)^d*(2:ℝ)^t < R*(2:ℝ)^t at low
  rw [mul_assoc,power] at low
  nlinarith only [hb,low,hlarge]

/-- The finite certificate proportions converge monotonically; every checked
depth yields a rigorous lower bound for their limit. -/
theorem limiting_proportion (D : ℕ) : ∃ c : ℝ,
    ((certified D).card : ℝ)/(2:ℝ)^D ≤ c ∧ c ≤ 1 ∧
    Tendsto (fun d : ℕ ↦ ((certified d).card : ℝ)/(2:ℝ)^d) atTop (𝓝 c) := by
  let f := fun d : ℕ ↦ ((certified d).card : ℝ)/(2:ℝ)^d
  have bounded : BddAbove (Set.range f) := ⟨1,by
    rintro _ ⟨d,rfl⟩
    exact proportion_le_one d⟩
  exact ⟨⨆ d, f d, le_ciSup bounded D, ciSup_le proportion_le_one,
    tendsto_atTop_ciSup proportion_monotone bounded⟩

open Finset

/-- Update an affine endpoint after appending one binary digit to the
chosen starting residue and taking the next accelerated step. -/
def update (bit : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  let k := bit*3^v.2 + v.1
  (halfStep k,v.2+k%2)

def treeCount : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → ℕ
  | 0, l, c, r => if c=l ∨ c=r then 1 else 0
  | t+1, l, c, r =>
    if c=l ∨ c=r then 2^(t+1) else
      treeCount t (update 0 l) (update 0 c) (update 0 r) +
      treeCount t (update 1 l) (update 1 c) (update 1 r)


theorem tree_of_match (t : ℕ) {l c r : ℕ × ℕ} (h : c=l ∨ c=r) :
    treeCount t l c r = 2^t := by cases t <;> simp [treeCount,h]

theorem tree_split (t : ℕ) (l c r : ℕ × ℕ) :
    treeCount (t+1) l c r = treeCount t (update 0 l) (update 0 c) (update 0 r) +
      treeCount t (update 1 l) (update 1 c) (update 1 r) := by
  rw [treeCount]
  split_ifs with h
  · have h' (bit : ℕ) : update bit c = update bit l ∨ update bit c = update bit r :=
      h.imp (congrArg _) (congrArg _)
    rw [tree_of_match t (h' 0),tree_of_match t (h' 1),pow_succ]
    omega
  · rfl

theorem update_zero (d a : ℕ) : update 0 (orbitData d a) = orbitData (d+1) a := by
  rw [append_half_step]
  simp [update]

theorem update_one (d a : ℕ) : update 1 (orbitData d a) = orbitData (d+1) (2^d+a) := by
  rw [append_half_step]
  have h := prefix_lift d a 1
  simp only [mul_one] at h
  rw [h]
  simp [update]

theorem sum_even_odd (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range (2*n), f k) =
      (∑ q ∈ Finset.range n, f (2*q)) + ∑ q ∈ Finset.range n, f (2*q+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2 = (2*n+1)+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    omega

def flag (l c r : ℕ × ℕ) : ℕ := if c=l ∨ c=r then 1 else 0

theorem tree_fibers (d t l c r : ℕ) :
    treeCount t (orbitData d l) (orbitData d c) (orbitData d r) =
    ∑ q ∈ Finset.range (2^t), flag (orbitData (d+t) (2^d*q+l))
      (orbitData (d+t) (2^d*q+c)) (orbitData (d+t) (2^d*q+r)) := by
  induction t generalizing d l c r with
  | zero => simp only [pow_zero,Finset.range_one,Finset.sum_singleton,mul_zero,
      zero_add,Nat.add_zero,treeCount,flag]
  | succ t ih =>
    rw [tree_split]
    simp only [update_zero,update_one,ih]
    rw [show d+(t+1) = (d+1)+t by omega,
      show (2:ℕ)^(t+1) = 2*2^t by ring, sum_even_odd]
    have even (q a : ℕ) : 2^d*(2*q)+a = 2^(d+1)*q+a := by ring
    have odd (q a : ℕ) : 2^d*(2*q+1)+a = 2^(d+1)*q+(2^d+a) := by ring
    simp only [even,odd]

theorem tree_counts_certified (d : ℕ) : treeCount d (0,0) (1,0) (2,0) = (certified d).card := by
  have h := tree_fibers 0 d 0 1 2
  simp only [orbitData,zero_add,pow_zero,one_mul,add_zero] at h
  rw [h]
  unfold certified
  have eq₁ : Finset.Icc 1 (2^d) = Finset.Ico 1 (1+2^d) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  let P := fun r : ℕ ↦ orbitData d r = orbitData d (r-1) ∨ orbitData d r = orbitData d (r+1)
  have cardB : ((Finset.Icc 1 (2^d)).filter P).card =
      ∑ r ∈ Finset.Icc 1 (2^d), if P r then (1:ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.sum_boole (R:=ℕ) P (Finset.Icc 1 (2^d))).symm
  rw [cardB,eq₁,Finset.sum_Ico_eq_sum_range]
  rw [show (1:ℕ)+2^d-1 = 2^d from Nat.add_sub_cancel_left 1 _]
  apply Finset.sum_congr rfl
  intro q _
  unfold flag P
  simp only [show 1+q=q+1 by omega,show q+1-1=q by omega,show q+1+1=q+2 by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem depth_sixteen : (certified 16).card = 41060 := by
  rw [← tree_counts_certified]
  decide +kernel

end CollatzNeighbors
