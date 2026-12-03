import RavskyMoments
import proofs.«Erdos1100.erdos_1100.variants.normal_order.R1.H4»

/-! Prime counts on the fourth-power scales used for coprime approximation.
The reciprocal-prime asymptotic is the checked `Mass377.natMertens` from
the repository's Erdős 1100 normal-order proof. -/

namespace RavskyCounts

open RavskyMoments Finset Filter Real
open scoped Topology BigOperators

noncomputable def L (t : ℕ) := log (log t)
noncomputable def high (δ : ℝ) (t : ℕ) : ℕ := ⌈(1+4*δ)*L t⌉₊
noncomputable def low (δ : ℝ) (t : ℕ) : ℕ := ⌊(1-4*δ)*L t⌋₊

theorem L_atTop : Tendsto L atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem primes_sparse {δ : ℝ} (δp : 0<δ) :
    ∀ᶠ h : ℕ in atTop, (h.primesLE.card:ℝ) ≤ δ*h := by
  have ch := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε:=1) zero_lt_one)
  have scale := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    ((log 4+1)/δ)
  filter_upwards [ch,scale,eventually_ge_atTop 2] with h hc hs h₂
  simp only [Nat.floor_natCast] at hc
  have logp : 0<log (h:ℝ) := log_pos (by exact_mod_cast (show 1<h by omega))
  have mul := (div_le_iff₀ δp).mp hs
  rw [Nat.primesLE_card_eq_primeCounting]
  apply hc.trans
  apply (div_le_iff₀ logp).mpr
  have use := mul_le_mul_of_nonneg_left mul (Nat.cast_nonneg (α:=ℝ) h)
  change (h:ℝ)*(log 4+1) ≤ h*(log h*δ) at use
  linarith

theorem mass_approx {δ : ℝ} (δp : 0<δ) :
    ∀ᶠ t : ℕ in atTop, |mass t.primesLE-L t| ≤ δ*L t := by
  obtain ⟨b,mertens⟩ := Mass377.natMertens
  have bounded := mertens.eventually (Metric.ball_mem_nhds b zero_lt_one)
  filter_upwards [bounded,L_atTop.eventually_ge_atTop ((|b|+1)/δ)] with t ht hl
  have a : |mass t.primesLE-L t-b|<1 := by
    simpa [Metric.mem_ball,Real.dist_eq,mass,weight,L,one_div,sub_sub,add_comm] using ht
  have bnd := (div_le_iff₀ δp).mp hl
  have tri := abs_add_le (mass t.primesLE-L t-b) b
  rw [sub_add_cancel] at tri
  linarith

/-- Beyond t, the part of the radical of m ≤ t^4 has at most three primes. -/
theorem omega_upper {m t : ℕ} (mp : 0 < m) (mt : m≤t^4) :
    m.primeFactors.card ≤ count t.primesLE m + 3 := by
  classical
  let D := m.primeFactors.filter (t<·)
  have ds : D ⊆ m.primeFactors := filter_subset .. 
  have div : (∏ p ∈ D,p) ∣ m := (prod_dvd_prod_of_subset _ _ _ ds).trans m.prod_primeFactors_dvd
  have lower : (t+1)^D.card ≤ ∏ p ∈ D,p := by
    calc
      _ = ∏ _p ∈ D,(t+1) := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => (mem_filter.mp hp).2)
  have Dsmall : D.card≤3 := by
    by_contra! big
    have le : (t+1)^4 ≤ (t+1)^D.card := Nat.pow_le_pow_right (by omega) (by omega)
    have lt : t^4 < (t+1)^4 := Nat.pow_lt_pow_left (by omega) (by decide)
    exact lt.not_ge (le.trans (lower.trans ((Nat.le_of_dvd mp div).trans mt)))
  have eq : m.primeFactors.filter (·≤t) = t.primesLE.filter (·∣m) := by
    ext p
    simp [Nat.mem_primeFactors,Nat.mem_primesLE,mp.ne',and_comm,and_left_comm]
  have split := Finset.card_filter_add_card_filter_not (s:=m.primeFactors) (p:=(·≤t))
  simp only [not_le,eq] at split
  unfold count
  dsimp [D] at Dsmall
  omega

/-- At most π(H) of the primes counted up to t can be lost when a minimum
prime size H is imposed. -/
theorem count_le_large (m t H : ℕ) (mp : 0 < m) :
    count t.primesLE m ≤ (m.primeFactors.filter (H≤·)).card+H.primesLE.card := by
  classical
  let s := t.primesLE.filter (·∣m)
  have lo : s.filter (·<H) ⊆ H.primesLE := by
    intro p hp
    obtain ⟨hs,lt⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨lt.le,(Nat.mem_primesLE.mp (mem_filter.mp hs).1).2⟩
  have hi : s.filter (H≤·) ⊆ m.primeFactors.filter (H≤·) := by
    intro p hp
    obtain ⟨hs,ge⟩ := mem_filter.mp hp
    obtain ⟨pr,pm⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp pr).2,pm,mp.ne'⟩,ge⟩
  have split := Finset.card_filter_add_card_filter_not (s:=s) (p:=(H≤·))
  simp only [not_le] at split
  change s.card ≤ _
  rw [←split]
  exact add_le_add (card_le_card hi) (card_le_card lo)

end RavskyCounts
