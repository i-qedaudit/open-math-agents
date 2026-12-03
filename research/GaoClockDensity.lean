import OMAStatements.S_oeis_a400983
import research.CollatzNeighborPrefixes
import Mathlib

/-!
# Natural density for Gao's logarithmic Collatz clock

Gao proved that the set of adjacent starts which synchronize within log₂(m)
ordinary moves has a natural density. This file proves its existence in Lean
and identifies it with the supremum of computable periodic approximations.
We give explicit two-sided bounds for every cutoff. The conjectured value 1
is equivalent to this supremum being 1.

At each fixed depth a, a matching accelerated endpoint and odd count also
suffice for a matching ordinary profile by depth 2a. Thus every count from
the accelerated sequence A398792, when certified, yields a lower bound for
the density in the ordinary logarithmic-clock conjecture.

G.-G. Gao (1993), https://doi.org/10.1016/0012-365X(93)90240-T .
See Lagarias, entry 68 of https://arxiv.org/abs/math/0309224 ,
https://oeis.org/A400983 and https://oeis.org/A398792 .
Credit: @i-qedaudit
-/

namespace GaoClock
open OMA.S_oeis_a400983 Function Finset Filter
open scoped Classical Topology

/-- Endpoint and number of odd moves after d ordinary Collatz steps. -/
def profile : ℕ → ℕ → ℕ × ℕ
  | 0, m => (m, 0)
  | d+1, m =>
    let p := profile d (collatz m)
    (p.1, p.2+m%2)

theorem endpoint (d m : ℕ) : (profile d m).1 = collatz^[d] m := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih => exact ih (collatz m)

theorem step_lift (r q : ℕ) : collatz (2*q+r) = 6^(r%2)*q+collatz r := by
  have hp : (2*q+r)%2=r%2 := by omega
  by_cases he : r%2=0
  · simp only [collatz,hp,he,if_pos,pow_zero,one_mul]
    omega
  · have ho : r%2=1 := by omega
    simp [collatz,hp,ho]
    omega

theorem prefix_lift (d r q : ℕ) :
    profile d (2^d*q+r) = (6^(profile d r).2*q+(profile d r).1,(profile d r).2) := by
  induction d generalizing r q with
  | zero => simp [profile]
  | succ d ih =>
    have split : 2^(d+1)*q+r = 2*(2^d*q)+r := by ring
    have hp : (2^(d+1)*q+r)%2=r%2 := by rw [split]; omega
    have hs : collatz (2^(d+1)*q+r) = 2^d*(6^(r%2)*q)+collatz r := by
      rw [split,step_lift]
      ring
    simp only [profile]
    rw [hs,ih,hp]
    simp [pow_add,mul_assoc]

theorem step_bounds (m B : ℕ) (hB : 0<B) :
    6^(m%2)*m ≤ 2*collatz m ∧ 2*(collatz m+B) ≤ 6^(m%2)*(m+2*B) := by
  by_cases he : m%2=0
  · simp only [collatz,he,if_pos,pow_zero,one_mul]
    omega
  · have ho : m%2=1 := by omega
    simp only [collatz,ho,show ¬(1:ℕ)=0 by decide,if_false,pow_one]
    omega

/-- The additive offset in the affine iterate is bounded uniformly over
all parity words, even when the endpoint lies immediately after an odd move. -/
theorem scaled_bounds (d m : ℕ) :
    6^(profile d m).2*m ≤ 2^d*(profile d m).1 ∧
    2^d*(profile d m).1 ≤ 6^(profile d m).2*(m+2^d) := by
  induction d generalizing m with
  | zero => simp [profile]
  | succ d ih =>
    let A := 6^(profile d (collatz m)).2
    let E := (profile d (collatz m)).1
    obtain ⟨lo,hi⟩ := ih (collatz m)
    obtain ⟨slo,shi⟩ := step_bounds m (2^d) (Nat.two_pow_pos _)
    change A*collatz m ≤ 2^d*E at lo
    change 2^d*E ≤ A*(collatz m+2^d) at hi
    change 6^((profile d (collatz m)).2+m%2)*m ≤ 2^(d+1)*E ∧
      2^(d+1)*E ≤ 6^((profile d (collatz m)).2+m%2)*(m+2^(d+1))
    rw [pow_add,pow_succ]
    change A*6^(m%2)*m ≤ 2^d*2*E ∧ 2^d*2*E ≤ A*6^(m%2)*(m+2^d*2)
    constructor
    · calc
        _ = A*(6^(m%2)*m) := by ring
        _ ≤ A*(2*collatz m) := Nat.mul_le_mul_left A slo
        _ = 2*(A*collatz m) := by ring
        _ ≤ 2*(2^d*E) := Nat.mul_le_mul_left 2 lo
        _ = _ := by ring
    · calc
        _ = 2*(2^d*E) := by ring
        _ ≤ 2*(A*(collatz m+2^d)) := Nat.mul_le_mul_left 2 hi
        _ = A*(2*(collatz m+2^d)) := by ring
        _ ≤ A*(6^(m%2)*(m+2*2^d)) := Nat.mul_le_mul_left A shi
        _ = _ := by ring

theorem separate_scales {a b u v B : ℕ} (hab : a<b) (h : v+B<6*u) :
    6^a*(v+B)<6^b*u := by
  calc
    _ < 6^a*(6*u) := Nat.mul_lt_mul_of_pos_left h (pow_pos (by decide) _)
    _ = 6^(a+1)*u := by ring
    _ ≤ _ := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) hab)

/-- Within the logarithmic clock a common endpoint forces equal odd-step counts. -/
theorem equal_odds_of_meeting {d m : ℕ} (hbig : 2^d ≤ m)
    (h : (profile d m).1=(profile d (m+1)).1) :
    (profile d m).2=(profile d (m+1)).2 := by
  obtain ⟨lo,hi⟩ := scaled_bounds d m
  obtain ⟨lo',hi'⟩ := scaled_bounds d (m+1)
  have hm : 0 < m := (Nat.two_pow_pos d).trans_le hbig
  rw [← h] at lo' hi'
  rcases lt_trichotomy (profile d m).2 (profile d (m+1)).2 with ha|he|hb
  · exact ((lo'.trans hi).not_gt (separate_scales ha (by omega))).elim
  · exact he
  · exact ((lo.trans hi').not_gt (separate_scales hb (by omega))).elim

theorem after_meeting {α : Type*} {f : α → α} {a b : α} {j t : ℕ}
    (h : f^[j] a = f^[j] b) (ht : j ≤ t) : f^[t] a = f^[t] b := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Function.iterate_add_apply,h]

theorem shell_membership {d m : ℕ} (hl : 2^d ≤ m) (hh : m < 2^(d+1)) :
    m ∈ GaoSet ↔ profile d m = profile d (m+1) := by
  have hm : 0 < m := (Nat.two_pow_pos d).trans_le hl
  have hg : Nat.log 2 m = d := (Nat.log_eq_iff (Or.inr ⟨by decide,hm.ne'⟩)).2 ⟨hl,hh⟩
  constructor
  · rintro ⟨_,j,_,hj,h⟩
    rw [hg] at hj
    have e : (profile d m).1=(profile d (m+1)).1 := by
      simpa only [endpoint] using after_meeting h hj
    exact Prod.ext e (equal_odds_of_meeting hl e)
  · intro h
    have hd : 0 < d := by
      by_contra! hd
      have hz : d=0 := by omega
      rw [hz] at h
      exact (Nat.lt_succ_self m).ne (congrArg Prod.fst h)
    refine ⟨hm,d,hd,hg.ge,?_⟩
    simpa only [endpoint] using congrArg Prod.fst h

theorem translate_iff (d r q : ℕ) :
    profile d (2^d*q+r) = profile d (2^d*q+r+1) ↔ profile d r=profile d (r+1) := by
  change profile d (2^d*q+r) = profile d (2^d*q+(r+1)) ↔ _
  simp only [prefix_lift,Prod.mk.injEq]
  constructor
  · rintro ⟨e,o⟩
    rw [o] at e
    exact Prod.ext (Nat.add_left_cancel e) o
  · intro h
    simp [h]

/-- A point in the d-th shell is in Gao's set precisely when the two
ordinary profiles at its representatives coincide after d ordinary moves. -/
theorem residue_iff {d r : ℕ} (hr : r < 2^d) :
    2^d+r ∈ GaoSet ↔ profile d r=profile d (r+1) := by
  have h : 2^(d+1) = 2^d+2^d := by ring
  rw [shell_membership (Nat.le_add_right _ _) (by omega : 2^d+r < 2^(d+1))]
  simpa only [mul_one] using translate_iff d r 1

def unequalOdds (d : ℕ) : Finset ℕ := (range (2^d)).filter fun r ↦
  (profile d r).2 ≠ (profile d (r+1)).2

def unequalOffsets (d : ℕ) : Finset ℕ := (range (2^d)).filter fun r ↦
  (profile d r).2 = (profile d (r+1)).2 ∧ (profile d r).1 ≠ (profile d (r+1)).1

def badResidues (d : ℕ) : Finset ℕ := (range (2^d)).filter fun r ↦
  profile d r ≠ profile d (r+1)

noncomputable def badShell (d : ℕ) : Finset ℕ :=
  (Ico (2^d) (2^(d+1))).filter fun m ↦ m ∉ GaoSet

theorem split_residues (d : ℕ) :
    (badResidues d).card = (unequalOdds d).card+(unequalOffsets d).card := by
  have eq : badResidues d = unequalOdds d ∪ unequalOffsets d := by
    ext r
    simp only [badResidues,unequalOdds,unequalOffsets,mem_filter,mem_union,ne_eq,Prod.ext_iff]
    tauto
  have dj : Disjoint (unequalOdds d) (unequalOffsets d) := by
    apply Finset.disjoint_left.mpr
    intro r h₁ h₂
    exact (mem_filter.mp h₁).2 (mem_filter.mp h₂).2.1
  rw [eq,card_union_of_disjoint dj]

theorem shell_image (d : ℕ) : badShell d = (badResidues d).image (2^d+·) := by
  ext m
  have ht : 2^(d+1) = 2^d+2^d := by ring
  simp only [badShell,badResidues,mem_filter,mem_Ico,mem_image,mem_range]
  constructor
  · rintro ⟨⟨hl,hh⟩,h⟩
    let r := m-2^d
    have hr : r < 2^d := by dsimp [r]; omega
    have he : 2^d+r=m := by dsimp [r]; omega
    exact ⟨r,⟨hr,fun eq ↦ h (he ▸ (residue_iff hr).2 eq)⟩,he⟩
  · rintro ⟨r,⟨hr,hn⟩,rfl⟩
    exact ⟨⟨by omega,by omega⟩,fun h ↦ hn ((residue_iff hr).1 h)⟩

theorem shell_count (d : ℕ) :
    (badShell d).card = (unequalOdds d).card+(unequalOffsets d).card := by
  rw [shell_image,Finset.card_image_of_injective _ (fun _ _ he ↦ Nat.add_left_cancel he),split_residues]

noncomputable def before (N : ℕ) := ((Ico 1 N).filter fun m ↦ m ∉ GaoSet).card

noncomputable def good (N : ℕ) := (GaoSet ∩ Set.Icc 1 N).ncard

theorem before_mono : Monotone before := by
  intro n m h
  apply card_le_card
  intro x hx
  obtain ⟨hi,hx⟩ := mem_filter.mp hx
  obtain ⟨lo,high⟩ := mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,high.trans_le h⟩,hx⟩

theorem partition_prefix (N : ℕ) : good N+before (N+1)=N := by
  let U := Ico 1 (N+1)
  have eq : GaoSet ∩ Set.Icc 1 N = ↑(U.filter fun m ↦ m ∈ GaoSet) := by
    ext m
    simp only [Set.mem_inter_iff,Set.mem_Icc,Finset.mem_coe,mem_filter,U,mem_Ico]
    constructor
    · rintro ⟨hg,hl,hh⟩
      exact ⟨⟨hl,by omega⟩,hg⟩
    · rintro ⟨⟨hl,hh⟩,hg⟩
      exact ⟨hg,hl,by omega⟩
  have part := card_filter_add_card_filter_not (s:=U) (fun m ↦ m ∈ GaoSet)
  simpa only [good,eq,Set.ncard_coe_finset,before,U,Nat.card_Ico,Nat.add_sub_cancel]
    using part

theorem before_succ (d : ℕ) :
    before (2^(d+1)) = before (2^d)+(badShell d).card := by
  have h₁ : 1 ≤ 2^d := Nat.two_pow_pos _
  have h₂ : (2:ℕ)^d ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
  let A := (Ico 1 (2^d)).filter fun m ↦ m ∉ GaoSet
  have dj : Disjoint A (badShell d) := by
    apply disjoint_left.mpr
    intro m ha hb
    exact ((mem_Ico.mp (mem_filter.mp ha).1).2).not_ge ((mem_Ico.mp (mem_filter.mp hb).1).1)
  unfold before
  rw [← Finset.Ico_union_Ico_eq_Ico h₁ h₂,filter_union]
  exact card_union_of_disjoint dj

theorem distance (N : ℕ) (hn : 0 < N) :
    dist ((good N:ℝ)/N) 1 = (before (N+1):ℝ)/N := by
  have h : (good N:ℝ)+before (N+1)=N := by exact_mod_cast partition_prefix N
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have e : (good N:ℝ)/N + (before (N+1):ℝ)/N = 1 := by
    rw [← add_div,h,div_self hn'.ne']
  have b : 0 ≤ (before (N+1):ℝ)/N := by positivity
  rw [Real.dist_eq,abs_of_nonpos (by linarith : (good N:ℝ)/N-1 ≤ 0)]
  linarith

def RarePrefix : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
  (before (N+1):ℝ) < ε*N

theorem density_iff : (type_of% @OMA.S_oeis_a400983.main) ↔ RarePrefix := by
  constructor
  · intro h ε he
    filter_upwards [Metric.tendsto_nhds.mp h ε he,eventually_ge_atTop 1] with n h hn
    change dist ((good n:ℝ)/n) 1 < ε at h
    rw [distance n hn] at h
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp h
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h ε he,eventually_ge_atTop 1] with n h hn
    change dist ((good n:ℝ)/n) 1 < ε
    rw [distance n hn]
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr h

def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
  ((unequalOdds d).card : ℝ) < ε*(2:ℝ)^d

def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
  ((unequalOffsets d).card : ℝ) < ε*(2:ℝ)^d

theorem sum_shells {η : ℝ} (hη : 0 ≤ η) {D : ℕ}
    (h : ∀ d, D ≤ d → ((badShell d).card : ℝ) ≤ η*(2:ℝ)^d)
    {d : ℕ} (hd : D ≤ d) :
    (before (2^d):ℝ) ≤ before (2^D)+η*(2:ℝ)^d := by
  induction d, hd using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (mul_nonneg hη (by positivity))
  | succ d hd ih =>
    rw [before_succ,Nat.cast_add,pow_succ]
    linarith [h d hd]

theorem rare_of_shells (h₁ : H1) (h₂ : H2) : RarePrefix := by
  intro ε he
  obtain ⟨D,hs⟩ : ∃ D : ℕ, ∀ d, D ≤ d → ((badShell d).card:ℝ) ≤ (ε/4)*(2:ℝ)^d := by
    apply eventually_atTop.mp
    filter_upwards [h₁ (ε/8) (by positivity),h₂ (ε/8) (by positivity)] with d ha hb
    rw [shell_count,Nat.cast_add]
    linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(before (2^D):ℝ)/ε)
  filter_upwards [eventually_ge_atTop (max K (2^D))] with n hn
  let d := Nat.log 2 n
  have hDn : 2^D ≤ n := (le_max_right _ _).trans hn
  have hn' : 0 < n := (Nat.two_pow_pos D).trans_le hDn
  have hd : D ≤ d := Nat.le_log_of_pow_le (by decide) hDn
  have lower : 2^d ≤ n := Nat.pow_log_le_self 2 hn'.ne'
  have upper : n < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) n
  have inc : (before (n+1):ℝ) ≤ before (2^(d+1)) := by exact_mod_cast before_mono upper
  have acc := sum_shells (show 0 ≤ ε/4 by positivity) hs (d:=d+1) (by omega)
  have ld : (2:ℝ)^d ≤ n := by exact_mod_cast lower
  have sa : (ε/4)*(2:ℝ)^(d+1) ≤ (ε/4)*(2*n) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_succ]; linarith
  have hk : (K:ℝ) ≤ n := by exact_mod_cast (le_max_left K (2^D)).trans hn
  have fixed := (div_lt_iff₀ he).mp (hK.trans_le hk)
  nlinarith only [inc,acc,sa,fixed]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400983.main := by
  intro ha hb
  exact density_iff.mpr (rare_of_shells ha hb)

theorem shell_necessary (h : RarePrefix) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ((badShell d).card : ℝ) < ε*(2:ℝ)^d := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp (h (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop D] with d hd
  have hpow : D ≤ 2^(d+1) := hd.trans (by have h : d+1 < 2^(d+1) := Nat.lt_two_pow_self; omega)
  have acc := hD (2^(d+1)) hpow
  have incl : (badShell d).card ≤ before (2^(d+1)+1) := by
    apply card_le_card
    intro m hm
    obtain ⟨hi,hm⟩ := mem_filter.mp hm
    obtain ⟨lo,hi⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.two_pow_pos d).trans_le lo,by omega⟩,hm⟩
  have incl' : ((badShell d).card:ℝ) ≤ before (2^(d+1)+1) := by exact_mod_cast incl
  calc
    _ < (ε/2)*((2^(d+1):ℕ):ℝ) := incl'.trans_lt acc
    _ = _ := by push_cast; ring

theorem necessity (h : type_of% @OMA.S_oeis_a400983.main) : H1 ∧ H2 := by
  have rare := density_iff.mp h
  constructor <;> intro ε he <;> filter_upwards [shell_necessary rare ε he] with d hd <;>
    rw [shell_count,Nat.cast_add] at hd <;> linarith only [hd,
      Nat.cast_nonneg (α:=ℝ) (unequalOdds d).card,Nat.cast_nonneg (α:=ℝ) (unequalOffsets d).card]

/-- Append one ordinary step to an endpoint/count profile. -/
theorem append_step (d m : ℕ) : profile (d+1) m =
    (collatz (profile d m).1, (profile d m).2+(profile d m).1%2) := by
  induction d generalizing m with
  | zero => simp [profile]
  | succ d ih =>
    change ((profile (d+1) (collatz m)).1,(profile (d+1) (collatz m)).2+m%2) = _
    rw [ih]
    simp only [profile]
    congr 1
    omega

theorem extend_profile {d D x y : ℕ} (hd : d ≤ D) (e : profile d x = profile d y) :
    profile D x = profile D y := by
  induction D,hd using Nat.le_induction with
  | base => exact e
  | succ t _ ih => rw [append_step,append_step,ih]

def matched (d N : ℕ) : Finset ℕ := (range N).filter fun m ↦ profile d m = profile d (m+1)

def tally (d N : ℕ) := (matched d N).card

theorem tally_blocks (d q r : ℕ) :
    tally d (2^d*q+r) = q*tally d (2^d)+tally d r := by
  let w := fun m : ℕ ↦ if profile d m = profile d (m+1) then (1:ℕ) else 0
  have sum_w (N : ℕ) : tally d N = ∑ m ∈ range N, w m := by
    simpa only [tally,matched,w,Nat.cast_id] using
      (sum_boole (R:=ℕ) (fun m ↦ profile d m=profile d (m+1)) (range N)).symm
  have at_boundary (q r : ℕ) : tally d (2^d*q+r)=tally d (2^d*q)+tally d r := by
    simp only [sum_w,Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    simp only [w,translate_iff]
  have full (q : ℕ) : tally d (2^d*q)=q*tally d (2^d) := by
    induction q with
    | zero => simp [tally,matched]
    | succ q ih => rw [Nat.mul_succ,at_boundary,ih,Nat.succ_mul]
  rw [at_boundary,full]

theorem matched_mono {d D : ℕ} (hd : d ≤ D) (N : ℕ) : matched d N ⊆ matched D N := by
  intro m hm
  obtain ⟨hr,e⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hr,extend_profile hd e⟩

theorem tally_increase {d D N T : ℕ} (hd : d ≤ D) (hN : N ≤ T) :
    tally D N + tally d T ≤ tally d N + tally D T := by
  have diff : matched D N \ matched d N ⊆ matched D T \ matched d T := by
    intro m hm
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hm
    obtain ⟨hr,he⟩ := mem_filter.mp hm
    have hr' : m ∈ range T := mem_range.mpr ((mem_range.mp hr).trans_le hN)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr',he⟩,fun ht ↦ ?_⟩
    exact hn (mem_filter.mpr ⟨hr,(mem_filter.mp ht).2⟩)
  have c := card_le_card diff
  have sN := card_le_card (matched_mono hd N)
  have sT := card_le_card (matched_mono hd T)
  rw [card_sdiff_of_subset (matched_mono hd N),card_sdiff_of_subset (matched_mono hd T)] at c
  unfold tally
  omega

noncomputable def proportion (d : ℕ) : ℝ := (tally d (2^d):ℝ)/(2:ℝ)^d

theorem proportion_bounds (d : ℕ) : 0 ≤ proportion d ∧ proportion d ≤ 1 := by
  have bound : tally d (2^d) ≤ 2^d := (card_filter_le _ _).trans_eq (card_range _)
  constructor
  · unfold proportion; positivity
  · apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^d)).mpr
    simpa using (show (tally d (2^d):ℝ) ≤ (2:ℝ)^d by exact_mod_cast bound)

theorem proportion_mul (d : ℕ) : proportion d * (2:ℝ)^d = tally d (2^d) := by
  unfold proportion
  exact div_mul_cancel₀ _ (by positivity)

theorem dyadic_tally {d D : ℕ} (hd : d ≤ D) : (tally d (2^D):ℝ) = proportion d*(2:ℝ)^D := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hd
  have w := tally_blocks d (2^v) 0
  simp only [Nat.add_zero,← pow_add,show tally d 0=0 by simp [tally,matched]] at w
  rw [w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← proportion_mul d,pow_add]
  ring

theorem proportion_monotone : Monotone proportion := by
  intro d D hd
  have c : (tally d (2^D):ℝ) ≤ tally D (2^D) := by exact_mod_cast card_le_card (matched_mono hd (2^D))
  rw [dyadic_tally hd,← proportion_mul D] at c
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^D)).mp c

theorem prefix_error (d N : ℕ) :
    |(tally d N:ℝ)-proportion d*N| ≤ (2:ℝ)^d := by
  let M := 2^d
  let q := N/M
  let r := N%M
  have de : M*q+r=N := Nat.div_add_mod N M
  have lr : r < M := Nat.mod_lt N (Nat.two_pow_pos _)
  have tr : tally d r ≤ r := (card_filter_le _ _).trans_eq (card_range _)
  have de' : (2:ℝ)^d*q+r=N := by exact_mod_cast de
  have exact_count : (tally d N:ℝ)=(q:ℝ)*tally d (2^d)+tally d r := by
    exact_mod_cast de ▸ tally_blocks d q r
  have cr : (tally d r:ℝ) ≤ (r:ℝ) := by exact_mod_cast tr
  have bound : (r:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast lr.le
  have pr : proportion d*r ≤ (r:ℝ) := by
    simpa using mul_le_mul_of_nonneg_right (proportion_bounds d).2 (show 0 ≤ (r:ℝ) by positivity)
  rw [exact_count,← de',← proportion_mul d]
  rw [abs_le]
  constructor <;> nlinarith only [cr,pr,bound,
    mul_nonneg (proportion_bounds d).1 (show 0 ≤ (r:ℝ) by positivity),Nat.cast_nonneg (α:=ℝ) (tally d r)]

theorem matching_implies_gao {d m : ℕ} (hl : 2^d ≤ m)
    (h : profile d m = profile d (m+1)) : m ∈ GaoSet := by
  have hm : 0 < m := (Nat.two_pow_pos d).trans_le hl
  have hd : 0 < d := by
    by_contra! hd
    have hz : d=0 := by omega
    rw [hz] at h
    exact (Nat.lt_succ_self m).ne (congrArg Prod.fst h)
  refine ⟨hm,d,hd,Nat.le_log_of_pow_le (by decide) hl,?_⟩
  simpa only [endpoint] using congrArg Prod.fst h

theorem gao_implies_extended {D m : ℕ} (hg : m ∈ GaoSet) (hm : m < 2^D) :
    profile D m = profile D (m+1) := by
  have hpos : 0 < m := hg.1
  have hd : Nat.log 2 m < D := (Nat.log_lt_iff_lt_pow (by decide) hpos.ne').2 hm
  apply extend_profile hd.le
  exact (shell_membership (Nat.pow_log_le_self 2 hpos.ne') (Nat.lt_pow_succ_log_self (by decide) m)).1 hg

noncomputable def hits (N : ℕ) : Finset ℕ := (range N).filter fun m ↦ m ∈ GaoSet

theorem hits_good (N : ℕ) : (hits N).card ≤ good N ∧ good N ≤ (hits N).card+1 := by
  have eq : GaoSet ∩ Set.Icc 1 N = ↑(hits (N+1)) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Icc,mem_coe,hits,mem_filter,mem_range]
    constructor
    · rintro ⟨hx,_,hu⟩
      exact ⟨by omega,hx⟩
    · rintro ⟨hu,hx⟩
      exact ⟨hx,hx.1,by omega⟩
  rw [good,eq,Set.ncard_coe_finset]
  constructor
  · apply card_le_card
    intro m hm
    obtain ⟨hr,hg⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans (Nat.lt_succ_self N)),hg⟩
  · have sub : hits (N+1) ⊆ insert N (hits N) := by
      intro m hm
      obtain ⟨hr,hg⟩ := mem_filter.mp hm
      have hh := mem_range.mp hr
      by_cases he : m=N
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),hg⟩))
    exact (card_le_card sub).trans (card_insert_le _ _)

theorem lower_count (d N : ℕ) : tally d N ≤ (hits N).card+2^d := by
  have sub : matched d N ⊆ hits N ∪ range (2^d) := by
    intro m hm
    obtain ⟨hr,he⟩ := mem_filter.mp hm
    by_cases hlo : 2^d ≤ m
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,matching_implies_gao hlo he⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  simpa only [tally,card_range] using (card_le_card sub).trans (card_union_le _ _)

theorem upper_count {D N : ℕ} (hN : N ≤ 2^D) : (hits N).card ≤ tally D N := by
  apply card_le_card
  intro m hm
  obtain ⟨hr,hg⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hr,gao_implies_extended hg ((mem_range.mp hr).trans_le hN)⟩

/-- The density at an arbitrary cutoff is trapped between a fixed
periodic profile and the additional profiles acquired by the next power of two. -/
theorem actual_bounds {d D N : ℕ} (hd : d ≤ D) (hN : N ≤ 2^D) :
    proportion d*N-2*(2:ℝ)^d ≤ good N ∧
    (good N:ℝ) ≤ proportion d*N+(2:ℝ)^d+1+(proportion D-proportion d)*(2:ℝ)^D := by
  obtain ⟨gl,gu⟩ := hits_good N
  have lo : (tally d N:ℝ) ≤ good N+(2:ℝ)^d := by
    exact_mod_cast (lower_count d N).trans (Nat.add_le_add_right gl _)
  have hi : (good N:ℝ) ≤ tally D N+1 := by
    exact_mod_cast gu.trans (Nat.add_le_add_right (upper_count hN) 1)
  have inc : (tally D N:ℝ)+tally d (2^D) ≤ tally d N+tally D (2^D) := by
    exact_mod_cast tally_increase hd hN
  rw [dyadic_tally hd,← proportion_mul D] at inc
  obtain ⟨el,eu⟩ := abs_le.mp (prefix_error d N)
  constructor <;> nlinarith only [lo,hi,inc,el,eu]

noncomputable def limitingDensity : ℝ := ⨆ d, proportion d

theorem bounded_props : BddAbove (Set.range proportion) := by
  refine ⟨1,?_⟩
  rintro _ ⟨d,rfl⟩
  exact (proportion_bounds d).2

theorem le_density (d : ℕ) : proportion d ≤ limitingDensity := le_ciSup bounded_props d

theorem density_le_one : limitingDensity ≤ 1 := ciSup_le fun d ↦ (proportion_bounds d).2

theorem limits_profile : Tendsto proportion atTop (𝓝 limitingDensity) :=
  tendsto_atTop_ciSup proportion_monotone bounded_props

/-- Gao's set has a natural density, equal to the supremum of the
proportions of matching finite ordinary-step profiles. -/
theorem natural_density :
    Tendsto (fun N : ℕ ↦ ((GaoSet ∩ Set.Icc 1 N).ncard:ℝ)/N) atTop (𝓝 limitingDensity) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,h⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp limits_profile) (ε/4) (by positivity))
  have near := h d le_rfl
  rw [Real.dist_eq,abs_lt] at near
  let M := (2:ℝ)^d
  obtain ⟨K,hK⟩ := exists_nat_gt (4*(M+1)/ε)
  filter_upwards [eventually_ge_atTop (max K (2^d))] with n hn
  have hdN : 2^d ≤ n := (le_max_right _ _).trans hn
  have hnN : 0 < n := (Nat.two_pow_pos d).trans_le hdN
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hnN
  let t := Nat.log 2 n
  have hdt : d ≤ t := Nat.le_log_of_pow_le (by decide) hdN
  have lt' : 2^t ≤ n := Nat.pow_log_le_self 2 hnN.ne'
  have hbound : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) n
  obtain ⟨lo,hi⟩ := actual_bounds (d:=d) (D:=t+1) (N:=n) (by omega) hbound.le
  change proportion d*n-2*M ≤ good n at lo
  change (good n:ℝ) ≤ proportion d*n+M+1+(proportion (t+1)-proportion d)*(2:ℝ)^(t+1) at hi
  have growth : (2:ℝ)^(t+1) ≤ 2*n := by
    have h : (2:ℝ)^t ≤ n := by exact_mod_cast lt'
    rw [pow_succ]; linarith
  have diff : (proportion (t+1)-proportion d)*(2:ℝ)^(t+1) ≤
      (limitingDensity-proportion d)*(2*n) :=
    mul_le_mul (sub_le_sub_right (le_density (t+1)) _) growth (by positivity) (sub_nonneg.mpr (le_density d))
  have closeN : (limitingDensity-proportion d)*(n:ℝ) < (ε/4)*n :=
    mul_lt_mul_of_pos_right (by linarith only [near.1]) hpos
  have hk : (K:ℝ) ≤ n := by exact_mod_cast (le_max_left K (2^d)).trans hn
  have small := (div_lt_iff₀ he).mp (hK.trans_le hk)
  have ep := mul_pos he hpos
  change dist ((good n:ℝ)/n) limitingDensity < ε
  rw [Real.dist_eq,abs_lt]
  constructor
  · have q : limitingDensity-ε < (good n:ℝ)/n := (lt_div_iff₀ hpos).mpr (by
      nlinarith only [lo,small,closeN,ep])
    linarith
  · have q : (good n:ℝ)/n < limitingDensity+ε := (div_lt_iff₀ hpos).mpr (by
      nlinarith only [hi,diff,small,closeN,ep])
    linarith

theorem conjecture_iff : (type_of% @OMA.S_oeis_a400983.main) ↔ limitingDensity=1 := by
  constructor
  · exact fun h ↦ tendsto_nhds_unique natural_density h
  · intro h
    simpa only [h] using natural_density

def acceleratedMatch (a r : ℕ) : Prop :=
  CollatzNeighbors.orbitData a r = CollatzNeighbors.orbitData a (r+1)

instance (a r : ℕ) : Decidable (acceleratedMatch a r) :=
  inferInstanceAs (Decidable (CollatzNeighbors.orbitData a r=CollatzNeighbors.orbitData a (r+1)))

def acceleratedCount (a N : ℕ) := ((range N).filter (acceleratedMatch a)).card

theorem periodic_accelerated (a q r : ℕ) : acceleratedMatch a (2^a*q+r) ↔ acceleratedMatch a r := by
  unfold acceleratedMatch
  change CollatzNeighbors.orbitData a (2^a*q+r) = CollatzNeighbors.orbitData a (2^a*q+(r+1)) ↔ _
  simp only [CollatzNeighbors.prefix_lift,Prod.mk.injEq]
  constructor
  · rintro ⟨e,o⟩
    rw [o] at e
    exact Prod.ext (Nat.add_left_cancel e) o
  · intro h
    simp [h]

/-- Every accelerated match is an ordinary profile match by clock 2a,
including representatives below the finite clock threshold. -/
theorem accelerated_to_ordinary {a m : ℕ} (h : acceleratedMatch a m) :
    profile (2*a) m=profile (2*a) (m+1) := by
  let M := 2^(2*a)+m
  have p : (2:ℕ)^(2*a)=2^a*2^a := by rw [← pow_add]; congr 1; omega
  have hm : acceleratedMatch a M := by
    dsimp [M]; rw [p]; exact (periodic_accelerated a _ _).2 h
  change CollatzNeighbors.orbitData a M = CollatzNeighbors.orbitData a (M+1) at hm
  let j := a+(CollatzNeighbors.orbitData a M).2
  have hj : j ≤ 2*a := by dsimp [j]; have := CollatzNeighbors.odd_moves_le a M; omega
  have e : collatz^[j] M = collatz^[j] (M+1) := by
    change OMA.S_oeis_a400487.step^[a+(CollatzNeighbors.orbitData a M).2] M =
      OMA.S_oeis_a400487.step^[a+(CollatzNeighbors.orbitData a M).2] (M+1)
    rw [CollatzNeighbors.prefix_clock,hm,CollatzNeighbors.prefix_clock]
  have ends : (profile (2*a) M).1=(profile (2*a) (M+1)).1 := by
    simpa only [endpoint] using after_meeting e hj
  have same : profile (2*a) M=profile (2*a) (M+1) :=
    Prod.ext ends (equal_odds_of_meeting (Nat.le_add_right _ _) ends)
  have move := translate_iff (2*a) m 1
  simpa only [mul_one] using (move.mp (by simpa only [mul_one] using same))

theorem accelerated_blocks (a q : ℕ) :
    acceleratedCount a (2^a*q)=q*acceleratedCount a (2^a) := by
  let w := fun m : ℕ ↦ if acceleratedMatch a m then (1:ℕ) else 0
  have sum_w (N : ℕ) : acceleratedCount a N=∑ m ∈ range N,w m := by
    simpa only [acceleratedCount,w,Nat.cast_id] using
      (sum_boole (R:=ℕ) (acceleratedMatch a) (range N)).symm
  induction q with
  | zero => simp [acceleratedCount]
  | succ q ih =>
    rw [Nat.mul_succ,Nat.succ_mul]
    rw [sum_w,Finset.sum_range_add,← sum_w,ih]
    congr 1
    rw [sum_w]
    apply sum_congr rfl
    intro m _
    simp only [w,periodic_accelerated]

theorem tree_accelerated_count (a : ℕ) :
    CollatzNeighbors.treeCount a (1,0) (0,0) (1,0)=acceleratedCount a (2^a) := by
  have h := CollatzNeighbors.tree_fibers 0 a 1 0 1
  simp only [CollatzNeighbors.orbitData,zero_add,pow_zero,one_mul,add_zero,CollatzNeighbors.flag,or_self] at h
  rw [h]
  unfold acceleratedCount
  change (∑ r ∈ range (2^a), if acceleratedMatch a r then (1:ℕ) else 0) = _
  simpa only [Nat.cast_id] using (sum_boole (R:=ℕ) (acceleratedMatch a) (range (2^a)))

/-- Any checked accelerated residue count gives a lower bound for the
natural density in Gao's original, ordinary-clock sets. -/
theorem accelerated_density_bound (a : ℕ) :
    (acceleratedCount a (2^a):ℝ)/(2:ℝ)^a ≤ limitingDensity := by
  have p : (2:ℕ)^(2*a)=2^a*2^a := by rw [← pow_add]; congr 1; omega
  have sub : (range (2^(2*a))).filter (acceleratedMatch a) ⊆ matched (2*a) (2^(2*a)) := by
    intro m hm
    obtain ⟨hh,hm⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hh,accelerated_to_ordinary hm⟩
  have c : 2^a*acceleratedCount a (2^a) ≤ tally (2*a) (2^(2*a)) := by
    have h : acceleratedCount a (2^(2*a)) ≤ tally (2*a) (2^(2*a)) := card_le_card sub
    rwa [show acceleratedCount a (2^(2*a))=2^a*acceleratedCount a (2^a) by rw [p,accelerated_blocks]] at h
  apply le_trans _ (le_density (2*a))
  unfold proportion
  have cr : (2:ℝ)^a*(acceleratedCount a (2^a):ℝ) ≤ tally (2*a) (2^(2*a)) := by exact_mod_cast c
  have pp : (2:ℝ)^(2*a)=(2:ℝ)^a*(2:ℝ)^a := by exact_mod_cast p
  rw [pp,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right cr (by positivity : 0 ≤ (2:ℝ)^a)]

end GaoClock
