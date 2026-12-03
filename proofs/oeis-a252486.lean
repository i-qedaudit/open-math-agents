import OMAStatements.S_oeis_a252486

-- Credit: @i-qedaudit

/-!
# Sixth-power Waring bounds for OEIS A252486

The bit masks certify representations by positive sixth powers. Adding one
more power extends an interval as far as successive translates overlap.
The starting intervals and their checks are specific to sixth powers.
The interval method follows L. E. Dickson and the earlier A252486 reduction
by @kaleidoKurt. The bit-mask soundness proof adapts the seventh-power
certificate of @JohannesDav in lefttosolve2/open-math-agents PR 166322.
The Fourier count, quadrature, complete sums, and Weyl differencing
adapt that proof to degree six. The proof bounds the minor arcs by differencing
and the major arcs by an explicit modular density and a real convolution integral.
Together these estimates give the required unconditional sixth-power bound.
-/

namespace SixthPowerCover

/-- A positive sixth-power representation with at most the indicated number of terms. -/
def Represented (slots value : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length ≤ slots ∧ (∀ b ∈ xs, 0 < b) ∧ (xs.map (· ^ 6)).sum = value

private theorem more {s t n : ℕ} (h : Represented s n) (hst : s ≤ t) : Represented t n := by
  obtain ⟨xs, hx, hp, he⟩ := h
  exact ⟨xs, hx.trans hst, hp, he⟩

private theorem add_power {s n b : ℕ} (h : Represented s n) (hb : 0 < b) :
    Represented (s+1) (b^6 + n) := by
  obtain ⟨xs, hx, hp, he⟩ := h
  exact ⟨b :: xs, by simp; omega, by simpa using And.intro hb hp, by simp [he]⟩

private def extendBits (old mask : ℕ) (bases : List ℕ) (acc : ℕ) : ℕ :=
  bases.foldl (fun z b => z ||| ((old <<< (b^6)) &&& mask)) acc

private theorem extend_sound {old mask s : ℕ} (bases : List ℕ)
    (hp : ∀ b ∈ bases, 0 < b) (ho : ∀ m, old.testBit m → Represented s m)
    (acc : ℕ) (ha : ∀ m, acc.testBit m → Represented (s+1) m) :
    ∀ m, (extendBits old mask bases acc).testBit m → Represented (s+1) m := by
  induction bases generalizing acc with
  | nil => exact ha
  | cons b bs ih =>
    apply ih (fun x hx => hp x (.tail _ hx))
    intro m hm
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with h | ⟨⟨hb, hit⟩, _⟩
    · exact ha _ h
    · simpa [Nat.add_sub_of_le hb] using add_power (ho _ hit) (hp b (.head _))

private def bits (bases : List ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 1
  | s+1 => let old := bits bases mask s; extendBits old mask bases old

private theorem bits_sound (bases : List ℕ) (hp : ∀ b ∈ bases, 0 < b) (mask s m : ℕ)
    (hm : (bits bases mask s).testBit m) : Represented s m := by
  induction s generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨[], by simp, by simp, by simp⟩
    | succ m => simp [bits, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
  | succ s ih =>
    exact extend_sound bases hp (fun _ h => ih _ h) _ (fun _ h => more (ih _ h) (by omega)) m hm

private def Covers (s L W : ℕ) : Prop := ∀ m, L ≤ m → m ≤ L+W → Represented s m

private theorem read_bits (bases : List ℕ) (hp : ∀ b ∈ bases, 0 < b) (s L W : ℕ)
    (table : bits bases ((1 <<< (L+W+1))-1) s >>> L = (1 <<< (W+1))-1) : Covers s L W := by
  intro m hL hU
  apply bits_sound bases hp ((1 <<< (L+W+1))-1)
  have h := congrArg (fun z : ℕ => z.testBit (m-L)) table
  change (_ >>> L).testBit (m-L) = (((1 : ℕ) <<< (W+1))-1).testBit (m-L) at h
  have mask_bit : (((1 : ℕ) <<< (W+1))-1).testBit (m-L) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hL, mask_bit] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem high_seed : Covers 18 32052908 27947092 :=
  read_bits [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
    18 32052908 27947092 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem low_seed : Covers 52 704 (65536-704) :=
  read_bits [1,2,3,4,5,6] (by decide) 52 704 (65536-704) (by decide +kernel)

/-- The difference between consecutive sixth powers, as a polynomial in the smaller base. -/
private def gap (x : ℕ) := 6*x^5+15*x^4+20*x^3+15*x^2+6*x+1

private theorem step_eq (x : ℕ) : (x+1)^6 = x^6+gap x := by unfold gap; ring

private theorem gap_le {x y : ℕ} (h : x ≤ y) : gap x ≤ gap y := by unfold gap; gcongr

private theorem extend {s L W : ℕ} (cover : Covers s L W) (r : ℕ)
    (overlap : ∀ j < r, gap j ≤ W+1) : Covers (s+1) L (W+r^6) := by
  induction r with
  | zero =>
    intro m hL hU
    exact more (cover _ hL (by simpa using hU)) (by omega)
  | succ r ih =>
    intro m hL hU
    by_cases hm : m ≤ L+(W+r^6)
    · exact ih (fun j hj => overlap j (by omega)) _ hL hm
    · have hg := overlap r (by omega)
      have he := step_eq r
      have hLo : L ≤ m-(r+1)^6 := by omega
      have hHi : m-(r+1)^6 ≤ L+W := by omega
      have hx : (r+1)^6+(m-(r+1)^6) = m := by omega
      simpa only [hx] using add_power (cover _ hLo hHi) (Nat.zero_lt_succ r)

private theorem extend_radius {s L W : ℕ} (h : Covers s L W) (r : ℕ)
    (hr : gap (r-1) ≤ W+1) : Covers (s+1) L (W+r^6) :=
  extend h r (fun _ hj => (gap_le (by omega)).trans hr)

private theorem shrink {s L W W' : ℕ} (h : Covers s L W) (hw : W' ≤ W) : Covers s L W' :=
  fun m hL hU => h m hL (by omega)

private theorem extend_dyadic {s L e : ℕ} (h : Covers s L (2^e)) (he : 3 ≤ e) :
    Covers (s+1) L (2^(6*((e-3)/5))) := by
  let k := (e-3)/5
  have upper : 5*k+3 ≤ e := by dsimp [k]; omega
  have h' := extend h (2^k) (by
    intro j hj
    have hgap : gap j ≤ 6*(j+1)^5 := by unfold gap; ring_nf; omega
    have hp : (j+1)^5 ≤ (2^k)^5 := Nat.pow_le_pow_left (by omega) 5
    have hp' : 8*(2^k)^5 = 2^(5*k+3) := by rw [pow_add, ← pow_mul]; ring_nf
    calc
      gap j ≤ 6*(j+1)^5 := hgap
      _ ≤ 8*(2^k)^5 := by omega
      _ = 2^(5*k+3) := hp'
      _ ≤ 2^e+1 := by have := Nat.pow_le_pow_right (by decide : 0 < 2) upper; omega)
  apply shrink h'
  change 2^(6*k) ≤ 2^e+(2^k)^6
  calc
    2^(6*k) = (2^k)^6 := by rw [← pow_mul, Nat.mul_comm k 6]
    _ ≤ 2^e+(2^k)^6 := Nat.le_add_left _ _

private def exponent (e : ℕ) : ℕ → ℕ
  | 0 => e
  | n+1 => 6*((exponent e n-3)/5)

private theorem exponent_large {e : ℕ} (he : 30 ≤ e) (n : ℕ) : 30 ≤ exponent e n := by
  induction n with
  | zero => exact he
  | succ n ih => simp only [exponent]; omega

private theorem iterate_dyadic {s L e : ℕ} (h : Covers s L (2^e)) (he : 30 ≤ e) (n : ℕ) :
    Covers (s+n) L (2^(exponent e n)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact extend_dyadic ih (by have := exponent_large he n; omega)

private def grown (W : ℕ) : List ℕ → ℕ
  | [] => W
  | r :: rs => grown (W+r^6) rs

private def fits (W : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => decide (gap (r-1) ≤ W+1) && fits (W+r^6) rs

private theorem grow {s L W : ℕ} (h : Covers s L W) (rs : List ℕ) (ok : fits W rs) :
    Covers (s+rs.length) L (grown W rs) := by
  induction rs generalizing s W with
  | nil => exact h
  | cons r rs ih =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hr, hs⟩ := ok
    have h' := ih (extend_radius h r hr) hs
    change Covers (s+(rs.length+1)) L (grown (W+r^6) rs)
    rwa [show s+(rs.length+1) = s+1+rs.length by omega]

private def lowRadii := [6,7,8,10,12,15,19]
private def highRadii := [22,30,43,65,107,192,386,890,2422,8046,33973,191314,1522189]

/-- Every integer from 704 through the stated bound has a representation using at most 63 terms. -/
theorem finite_cover (m : ℕ) (hm : 704 ≤ m) (hu : m ≤ 2^33462) : Represented 63 m := by
  by_cases hsmall : m ≤ 32052908
  · have h : Covers 59 704 62913771 := grow low_seed lowRadii (by decide)
    exact more (h m hm (by omega)) (by decide)
  · have h := grow high_seed highRadii (by decide)
    have h31 : Covers 31 32052908 (2^123) := shrink h (by decide)
    have h63 : Covers 63 32052908 (2^33462) := iterate_dyadic h31 (by decide) 32
    exact h63 m (by omega) (hu.trans (Nat.le_add_left _ _))

open OMA.S_oeis_a252486

theorem at_two : a 2 = 64 := by
  have ne : {k : ℕ | ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < 2) ∧
      ∑ i, (f i)^6 = 2^6}.Nonempty := ⟨64, fun _ => 1, by simp, by simp⟩
  obtain ⟨f, hf, hs⟩ := Nat.sInf_mem ne
  have ones : ∀ i, f i = 1 := fun i => by have := hf i; omega
  simpa [ones, a] using hs

private theorem from_remainder {n : ℕ} (hn : 2 ≤ n) (hr : Represented 63 (n^6-1)) :
    a n ≤ a 2 := by
  obtain ⟨xs, hlen, hpos, hsum⟩ := hr
  let ys := 1 :: xs
  have hn6 : 0 < n^6 := pow_pos (by omega) _
  have hy : ∀ b ∈ ys, 0 < b ∧ b < n := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · omega
    · refine ⟨hpos b h, ?_⟩
      have ble : b^6 ≤ (xs.map (· ^ 6)).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨b,h,rfl⟩)
      by_contra! bad
      have := Nat.pow_le_pow_left bad 6
      omega
  rw [at_two]
  apply le_trans (Nat.sInf_le (m := ys.length) (s := {k : ℕ | ∃ f : Fin k → ℕ,
    (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, (f i)^6 = n^6}) ?_) (by dsimp [ys]; omega)
  refine ⟨ys.get, fun i => hy _ (ys.get_mem i), ?_⟩
  change (∑ i, ((· ^ 6) ∘ ys.get) i) = n^6
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]
  simp [ys, hsum]
  omega

/-- The finite part of the conjecture, with the same sequence definition as the catalogue. -/
theorem finite_catalogue (n : ℕ) (hn : 2 ≤ n) (hb : n ≤ 2^5577) : a n ≤ a 2 := by
  by_cases h : n = 2
  · subst n; rfl
  apply from_remainder hn
  apply finite_cover
  · have := Nat.pow_le_pow_left (show 3 ≤ n by omega) 6
    omega
  · have hp := Nat.pow_le_pow_left hb 6
    rw [← pow_mul] at hp
    exact (Nat.sub_le _ _).trans hp

/-- It suffices to formalize the large-integer consequence of Pillai's Lemma 18. -/
theorem catalogue_of_large (large : ∀ m : ℕ, 2^10000 ≤ m → Represented 63 m) :
    ∀ n : ℕ, 2 ≤ n → a n ≤ a 2 := by
  intro n hn
  by_cases h : n = 2
  · subst n; rfl
  apply from_remainder hn
  by_cases hbig : 2^10000 ≤ n^6-1
  · exact large _ hbig
  · apply finite_cover
    · have := Nat.pow_le_pow_left (show 3 ≤ n by omega) 6
      omega
    · exact (Nat.le_of_lt (Nat.lt_of_not_le hbig)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 10000 ≤ 33462))

namespace Pillai

open Real

private theorem small_logs : log 2 < 1 ∧ log 6 < 2 ∧ log 7 < 2 ∧ log 20 < 4 := by
  have he : (27:ℝ)/10 < exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₂ : (7:ℝ) < exp 2 := by
    have hp := pow_lt_pow_left₀ he (by norm_num) (by decide : 2 ≠ 0)
    have heq : exp 2 = exp 1 ^ 2 := by simp
    rw [heq]
    norm_num at hp
    linarith
  have h₄ : (20:ℝ) < exp 4 := by
    rw [show (4:ℝ) = 2+2 by norm_num, Real.exp_add]
    nlinarith
  exact ⟨(log_lt_iff_lt_exp (by norm_num)).2 Real.exp_one_gt_two,
    (log_lt_iff_lt_exp (by norm_num)).2 (by linarith),
    (log_lt_iff_lt_exp (by norm_num)).2 h₂, (log_lt_iff_lt_exp (by norm_num)).2 h₄⟩

private theorem log_window (x : ℝ) (hx : 1000 ≤ x) : log (x+1) ≤ x/100 := by
  have hex : exp 10 = exp 1 ^ 10 := by simp
  have hp := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide : 10 ≠ 0)
  have hbase : log 1001 < 10 := (log_lt_iff_lt_exp (by norm_num)).2 (by rw [hex]; linarith)
  have h := log_le_sub_one_of_pos (show 0 < (x+1)/1001 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at h
  linarith

/-- The logarithm of H on page 31 of Pillai, with i=2 and rho=19/20. -/
noncomputable def logH (x : ℝ) :=
  -Real.log 2 + ((19/20)*x-Real.log 6)/64 - (3/8)*Real.log (x+1)

noncomputable def majorLower (x : ℝ) := Real.exp (13*x-20)
noncomputable def middleUpper (x : ℝ) := 7*Real.exp ((19/20)*x)
noncomputable def minorUpper (x : ℝ) := Real.exp (x-logH x)

private theorem margins (x : ℝ) (hx : 1000 ≤ x) :
    38 < 19*logH x - 6*(5/6:ℝ)^22*x ∧
    76 < ((19/20)-6*(5/6:ℝ)^22)*x := by
  obtain ⟨h₂,h₆,_,_⟩ := small_logs
  have hw := log_window x hx
  have hp : (6:ℝ)*(5/6)^22 < 19/150 := by norm_num
  have hp' := mul_lt_mul_of_pos_right hp (by linarith : 0 < x)
  unfold logH
  constructor <;> linarith

private theorem density_scaled_lower (x X : ℝ)
    (hX : Real.exp (6*(1-(5/6:ℝ)^22)*x)/(4*6^6) ≤ X) :
    Real.exp ((19-6*(5/6:ℝ)^22)*x-34) ≤ majorLower x*X := by
  obtain ⟨l₂,l₆,_,_⟩ := small_logs
  have c : (4:ℝ)*6^6 < Real.exp 14 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mp
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith
  calc
    _ = Real.exp (13*x-20) * (Real.exp (6*(1-(5/6:ℝ)^22)*x) / Real.exp 14) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) c.le).trans hX) (Real.exp_pos _).le

/-- These constants leave enough room between the major contribution and both minor errors. -/
theorem numerical_dominance (x X : ℝ) (hx : 1000 ≤ x)
    (hX : Real.exp (6*(1-(5/6:ℝ)^22)*x)/(4*6^6) ≤ X) :
    middleUpper x ^ 19 + minorUpper x ^ 19 < majorLower x * X := by
  obtain ⟨h₁,h₂⟩ := margins x hx
  obtain ⟨_,_,l₇,_⟩ := small_logs
  let L := (19-6*(5/6:ℝ)^22)*x-34
  have lower := density_scaled_lower x X hX
  have mid : middleUpper x ^ 19 < Real.exp (L-1) := by
    have me : middleUpper x = Real.exp (Real.log 7 + (19/20)*x) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]; rfl
    rw [me, ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.mpr
    dsimp only [L]
    push_cast
    linarith
  have minor : minorUpper x ^ 19 < Real.exp (L-1) := by
    unfold minorUpper
    rw [← Real.exp_nat_mul]
    apply Real.exp_lt_exp.mpr
    dsimp only [L]
    push_cast
    linarith
  have two : 2*Real.exp (L-1) ≤ Real.exp L := calc
    _ ≤ Real.exp 1 * Real.exp (L-1) :=
      mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact (add_lt_add mid minor).trans_le (by linarith only [two, (show Real.exp L ≤ majorLower x * X from lower)])

/-- The logarithmic forms of conditions (10) and (11) in Pillai's Lemma 18.
Here x = log P and ag = log(A) + log(the singular series). -/
theorem changed_conditions (x ag : ℝ) (hx : 1000 ≤ x) (hag : -14 ≤ ag) :
    (19/6+2)*log 2 + 6*log 6 - ag ≤
      19*(-log 2 + ((19/20)*x-log 6)/64 - (3/8)*log (x+1)) - 6*(5/6)^22*x ∧
    19*log 7 + (19/6)*log 2 + log 20 + 6*log 6 - ag ≤
      (19/20)*x - 6*(5/6)^22*x := by
  obtain ⟨h₂,h₆,h₇,h₂₀⟩ := small_logs
  have hw := log_window x hx
  have hp : (6:ℝ)*(5/6)^22 < 19/150 := by norm_num
  have hp' := mul_lt_mul_of_pos_right hp (by linarith : 0 < x)
  constructor <;> linarith

/-- The analytic threshold falls inside the interval verified in the finite certificate. -/
theorem analytic_overlap : Real.exp 6000 < (2:ℝ)^10000 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have he3 : Real.exp 1 ^ 3 < (2:ℝ)^5 := by
    have hp := pow_lt_pow_left₀ he (Real.exp_nonneg _) (by decide : 3 ≠ 0)
    norm_num at hp ⊢
    linarith
  have hp := pow_lt_pow_left₀ he3 (by positivity) (by decide : 2000 ≠ 0)
  rw [← pow_mul, ← pow_mul] at hp
  have eq : Real.exp 6000 = Real.exp 1 ^ 6000 := by simp
  rw [eq]
  exact hp

end Pillai

namespace Pillai

open MeasureTheory AddCircle

abbrev Circle := AddCircle (1 : ℝ)

/-- The ordinary Weyl sum in Pillai's argument, over positive integer bases up to P. -/
noncomputable def broadSum (P : ℕ) (t : Circle) : ℂ :=
  ∑ b ∈ Finset.Icc 1 P, fourier ((b : ℤ)^6) t

/-- The different integers at most N/4 representable by 22 positive sixth powers or fewer. -/
noncomputable def smallValues (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N/4+1)).filter (Represented 22)

/-- The remainder after taking the largest sixth power that fits. -/
private def sixthRem (m : ℕ) := m - (Nat.nthRoot 6 m)^6

/-- Adding one to the remainder absorbs integer rounding in the density argument. -/
private theorem sixthRem_bound (m : ℕ) :
    (sixthRem m : ℝ)+1 ≤ 6*((m:ℝ)+1)^(5/6:ℝ) := by
  let b := Nat.nthRoot 6 m
  let a := ((m:ℝ)+1)^((6:ℝ)⁻¹)
  have hm : 0 ≤ (m:ℝ)+1 := by positivity
  have ha : 0 ≤ a := Real.rpow_nonneg hm _
  have ha6 : a^6 = (m:ℝ)+1 := Real.rpow_inv_natCast_pow hm (by decide : 6 ≠ 0)
  have hb : b^6 ≤ m := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hupper : m+1 ≤ (b+1)^6 := Nat.lt_pow_nthRoot_add_one (by decide) m
  have hb' : (b:ℝ)^6 ≤ m := by exact_mod_cast hb
  have hupper' : (m:ℝ)+1 ≤ ((b:ℝ)+1)^6 := by exact_mod_cast hupper
  have hb0 : 0 ≤ (b:ℝ) := by positivity
  have hba : (b:ℝ) ≤ a := by
    by_contra! hh
    have := pow_lt_pow_left₀ hh ha (by decide : 6 ≠ 0)
    linarith
  have hab : a ≤ (b:ℝ)+1 := by
    by_contra! hh
    have := pow_lt_pow_left₀ hh (by positivity) (by decide : 6 ≠ 0)
    linarith
  have step := abs_pow_sub_pow_le a (b:ℝ) 6
  rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg ha,
    abs_of_nonneg hb0, max_eq_left hba] at step
  have diff : a^6-(b:ℝ)^6 ≤ 6*a^5 := calc
    _ ≤ |a^6-(b:ℝ)^6| := le_abs_self _
    _ ≤ (a-(b:ℝ))*6*a^5 := by simpa using step
    _ ≤ 6*a^5 := by gcongr; linarith
  have hfive : a^5 = ((m:ℝ)+1)^(5/6:ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_mul_natCast hm]
    norm_num
  change ((m - b^6 : ℕ) : ℝ)+1 ≤ _
  rw [Nat.cast_sub hb, Nat.cast_pow, ← hfive]
  linarith

private def leftover (m : ℕ) : ℕ → ℕ
  | 0 => m
  | j+1 => sixthRem (leftover m j)

private theorem leftover_le (m j : ℕ) : leftover m j ≤ m := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (Nat.sub_le _ _).trans ih

private theorem greedy_representation (m j : ℕ) : Represented j (m - leftover m j) := by
  induction j with
  | zero => exact ⟨[], by simp, by simp, by simp [leftover]⟩
  | succ j ih =>
    let r := leftover m j
    let b := Nat.nthRoot 6 r
    have hr : r ≤ m := leftover_le m j
    have hb : b^6 ≤ r := Nat.pow_nthRoot_le (Or.inl (by decide))
    change Represented (j+1) (m-(r-b^6))
    have he : m-(r-b^6) = b^6+(m-r) := by omega
    rw [he]
    by_cases h : b = 0
    · simpa [h] using more ih (Nat.le_succ j)
    · exact add_power ih (Nat.pos_of_ne_zero h)

private theorem leftover_bound (m j : ℕ) :
    (leftover m j : ℝ)+1 ≤ 6^6*((m:ℝ)+1)^((5/6:ℝ)^j) := by
  have hm : 0 ≤ (m:ℝ)+1 := by positivity
  induction j with
  | zero =>
    simp only [leftover, pow_zero, Real.rpow_one]
    linarith
  | succ j ih =>
    have c : ((6:ℝ)^6)^(5/6:ℝ) = 6^5 := by
      rw [← Real.rpow_natCast_mul (by norm_num)]
      norm_num
    calc
      _ ≤ 6*((leftover m j:ℝ)+1)^(5/6:ℝ) := sixthRem_bound _
      _ ≤ 6*(6^6*((m:ℝ)+1)^((5/6:ℝ)^j))^(5/6:ℝ) := by gcongr
      _ = 6^6*((m:ℝ)+1)^((5/6:ℝ)^(j+1)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), c, ← Real.rpow_mul hm, pow_succ]
        ring_nf

/-- Pillai's Lemma 16 with k=6 and 22 terms. The set uses each distinct
representable value at most N/4 once. -/
theorem smallValues_density (N : ℕ) (hN : 0 < N) :
    (N:ℝ)^(1-(5/6:ℝ)^22)/(4*6^6) < ((smallValues N).card : ℝ) := by
  classical
  let φ := (5/6:ℝ)^22
  let B := (6:ℝ)^6 * (N:ℝ)^φ
  let K := ⌊B⌋₊
  let encode (m : ℕ) := (m - leftover m 22, leftover m 22)
  have maps : Set.MapsTo encode (Finset.range (N/4+1) : Finset ℕ)
      ((smallValues N) ×ˢ Finset.range K : Finset (ℕ × ℕ)) := by
    intro m hm
    have hmN : m < N/4+1 := Finset.mem_range.mp hm
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by dsimp [encode]; omega), greedy_representation m 22⟩
    · apply Finset.mem_range.mpr
      change leftover m 22+1 ≤ ⌊B⌋₊
      apply Nat.le_floor
      rw [Nat.cast_add, Nat.cast_one]
      apply (leftover_bound m 22).trans
      have hbase : (m:ℝ)+1 ≤ N := by exact_mod_cast (show m+1 ≤ N by omega)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by positivity)) (by norm_num)
  have inj : Set.InjOn encode (Finset.range (N/4+1) : Finset ℕ) := by
    intro x _ y _ he
    have hv := congrArg Prod.fst he
    have hr := congrArg Prod.snd he
    dsimp [encode] at hv hr
    have := leftover_le x 22
    have := leftover_le y 22
    omega
  have hc := Finset.card_le_card_of_injOn encode maps inj
  rw [Finset.card_range, Finset.card_product, Finset.card_range] at hc
  have hc' : ((N/4+1:ℕ):ℝ) ≤ (smallValues N).card * (K:ℝ) := by exact_mod_cast hc
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcap := hc'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hB) (by positivity))
  have hn4 : (N:ℝ) < 4*((N/4+1:ℕ):ℝ) := by exact_mod_cast (show N < 4*(N/4+1) by omega)
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  change (N:ℝ)^(1-φ)/(4*6^6) < _
  rw [Real.rpow_sub hn, Real.rpow_one]
  apply (div_lt_iff₀ (by norm_num)).2
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos hn _)).2
  dsimp only [B] at hcap
  calc
    (N:ℝ) < 4*((N/4+1:ℕ):ℝ) := hn4
    _ ≤ 4*((smallValues N).card * (6^6*(N:ℝ)^φ)) := by gcongr
    _ = _ := by ring

/-- Each representable integer contributes once, independently of its number of representations. -/
noncomputable def smallSum (N : ℕ) (t : Circle) : ℂ :=
  ∑ u ∈ smallValues N, fourier (u : ℤ) t

/-- The major-arc Fourier coefficient before the two sums of short representations are inserted. -/
noncomputable def ordinaryIntegrand (P : ℕ) (m : ℤ) (α : ℝ) : ℂ :=
  fourier (-m) (α : Circle) * broadSum P (α : Circle)^19

noncomputable def fullIntegrand (N P : ℕ) (α : ℝ) : ℂ :=
  ordinaryIntegrand P (N : ℤ) α * smallSum N (α : Circle)^2

private theorem broad_cont (P : ℕ) : Continuous (broadSum P) :=
  continuous_finsetSum _ (fun _ _ => (fourier _).continuous)

private theorem small_cont (N : ℕ) : Continuous (smallSum N) :=
  continuous_finsetSum _ (fun _ _ => (fourier _).continuous)

theorem ordinary_cont (P : ℕ) (m : ℤ) : Continuous (ordinaryIntegrand P m) :=
  ((fourier (-m)).continuous.mul ((broad_cont P).pow 19)).comp (AddCircle.continuous_mk' 1)

private theorem full_cont (N P : ℕ) : Continuous (fullIntegrand N P) :=
  (ordinary_cont P _).mul (((small_cont N).comp (AddCircle.continuous_mk' 1)).pow 2)

/-- Orthogonality of the distinct frequencies in the short sum. -/
theorem small_energy (N : ℕ) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖smallSum N (α : Circle)‖^2 = ((smallValues N).card : ℝ) := by
  classical
  let A := smallValues N
  let k (u : A) : ℤ := (u.val : ℤ)
  have injective : Function.Injective k :=
    fun a b h => Subtype.ext (Nat.cast_injective h)
  have ho := (orthonormal_fourier (T := (1:ℝ))).comp k injective
  have inner := ho.inner_sum (fun _ => (1:ℂ)) (fun _ => (1:ℂ)) Finset.univ
  let F : C(Circle, ℂ) := ∑ u, fourier (k u)
  have hi := MeasureTheory.ContinuousMap.inner_toLp haarAddCircle F F
  simp only [F, map_sum] at hi
  simp only [one_smul, Function.comp_apply, fourierLp, map_one, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at inner
  have hh := hi.symm.trans inner
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hh
  have mean : (∫ t : Circle, ‖∑ u, fourier (k u) t‖^2 ∂haarAddCircle) = (Fintype.card A : ℝ) := by
    apply Complex.ofReal_injective
    have move := (integral_ofReal (𝕜 := ℂ) (μ := (haarAddCircle : Measure Circle))
      (f := fun t : Circle => ‖∑ u, fourier (k u) t‖^2)).symm
    exact move.trans (by simpa using hh)
  have eq (t : Circle) : (∑ u, fourier (k u) t) = smallSum N t := by
    exact Finset.sum_attach A (fun u : ℕ => fourier (u:ℤ) t)
  simp_rw [eq] at mean
  rw [AddCircle.integral_haarAddCircle] at mean
  simp only [inv_one, one_smul, Fintype.card_coe] at mean
  have period := AddCircle.integral_preimage (1:ℝ) 0 (fun t => ‖smallSum N t‖^2)
  simpa only [zero_add] using period.trans mean

/-- Inserting the two short sums just changes the requested frequency from N to N-u-v. -/
private theorem expand_short_sums (N P : ℕ) (α : ℝ) :
    fullIntegrand N P α = ∑ u ∈ smallValues N, ∑ v ∈ smallValues N,
        ordinaryIntegrand P ((N:ℤ)-u-v) α := by
  calc
    _ = (ordinaryIntegrand P N α * smallSum N (α : Circle)) * smallSum N (α : Circle) := by
      unfold fullIntegrand; ring
    _ = ∑ u ∈ smallValues N, ∑ v ∈ smallValues N,
        (ordinaryIntegrand P N α * fourier (u:ℤ) (α : Circle)) * fourier (v:ℤ) (α : Circle) := by
      simp only [smallSum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      have he : -((N:ℤ)-u-v) = -(N:ℤ)+u+v := by ring
      simp only [ordinaryIntegrand, he, fourier_add]
      ring

/-- A uniform lower bound on the unweighted major-arc coefficients gives Pillai's major contribution. -/
theorem major_contribution (N P : ℕ) (E : Set ℝ) (sub : E ⊆ Set.Icc 0 1) (C : ℝ)
    (h : ∀ m : ℤ, (N:ℤ) ≤ 2*m → m ≤ N → C ≤ (∫ α in E, ordinaryIntegrand P m α).re) :
    C*((smallValues N).card : ℝ)^2 ≤ (∫ α in E, fullIntegrand N P α).re := by
  classical
  have int (m : ℤ) : IntegrableOn (ordinaryIntegrand P m) E :=
    (ordinary_cont P m).integrableOn_Icc.mono_set sub
  have sumint : (∫ α in E, fullIntegrand N P α) = ∑ u ∈ smallValues N,
      ∑ v ∈ smallValues N, ∫ α in E, ordinaryIntegrand P ((N:ℤ)-u-v) α := by
    simp_rw [expand_short_sums]
    rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => int _))]
    exact Finset.sum_congr rfl (fun u _ => integral_finsetSum _ (fun v _ => int _))
  rw [sumint]
  simp only [Complex.re_sum]
  have bounded {u : ℕ} (hu : u ∈ smallValues N) : 4*u ≤ N := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    omega
  calc
    _ = ∑ u ∈ smallValues N, ∑ v ∈ smallValues N, C := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => by
      have := bounded hu
      have := bounded hv
      exact h _ (by omega) (by omega)

/-- A pointwise bound for the ordinary Weyl sum on a minor arc costs only one factor of the
number of short sums, because their Fourier energy is exactly their cardinality. -/
theorem minor_contribution (N P : ℕ) (E : Set ℝ) (me : MeasurableSet E)
    (sub : E ⊆ Set.Ioc 0 1) (U : ℝ) (hU : 0 ≤ U)
    (h : ∀ α ∈ E, ‖broadSum P (α : Circle)‖ ≤ U) :
    ‖∫ α in E, fullIntegrand N P α‖ ≤ U^19*((smallValues N).card : ℝ) := by
  let S (α : ℝ) := ‖smallSum N (α : Circle)‖^2
  have cs : Continuous S := ((small_cont N).comp (AddCircle.continuous_mk' 1)).norm.pow 2
  have sub' := sub.trans Set.Ioc_subset_Icc_self
  have mass : ∫ α in E, S α ≤ ((smallValues N).card : ℝ) := calc
    _ ≤ ∫ α in Set.Ioc (0:ℝ) 1, S α := setIntegral_mono_set
      (cs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) sub.eventuallyLE
    _ = _ := small_energy N
  have point (α : ℝ) (hα : α ∈ E) : ‖fullIntegrand N P α‖ ≤ U^19*S α := by
    have he : ‖fourier (-(N:ℤ)) (α : Circle)‖ = 1 := _root_.Circle.norm_coe _
    simp only [fullIntegrand, ordinaryIntegrand, norm_mul, norm_pow, he, one_mul, S]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h _ hα) 19) (sq_nonneg _)
  calc
    _ ≤ ∫ α in E, ‖fullIntegrand N P α‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in E, U^19*S α := setIntegral_mono_on
      ((full_cont N P).norm.integrableOn_Icc.mono_set sub')
      ((continuous_const.mul cs).integrableOn_Icc.mono_set sub') me point
    _ = U^19*(∫ α in E, S α) := integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (pow_nonneg hU _)

/-- For an integer target N this is log P in the analytic estimates, with real P = N^(1/6). -/
noncomputable def logHeight (N : ℕ) := Real.log (N:ℝ) / 6

/-- The three arc estimates required of a Farey dissection. The integer P is the
upper index in the ordinary Weyl sum. -/
structure ArcBounds (N P : ℕ) where
  major : Set ℝ
  middle : Set ℝ
  minor : Set ℝ
  middle_measurable : MeasurableSet middle
  minor_measurable : MeasurableSet minor
  separate : Disjoint major middle
  separate_minor : Disjoint (major ∪ middle) minor
  cover : (major ∪ middle) ∪ minor = Set.Ioc 0 1
  major_bound : ∀ m : ℤ, (N:ℤ) ≤ 2*m → m ≤ N →
    majorLower (logHeight N) ≤ (∫ α in major, ordinaryIntegrand P m α).re
  middle_bound : ∀ α ∈ middle, ‖broadSum P (α : Circle)‖ ≤ middleUpper (logHeight N)
  minor_bound : ∀ α ∈ minor, ‖broadSum P (α : Circle)‖ ≤ minorUpper (logHeight N)

private theorem positive_sum {a b c : ℂ} {M U V X : ℝ} (hx : 0 < X)
    (ha : M*X^2 ≤ a.re) (hb : ‖b‖ ≤ U*X) (hc : ‖c‖ ≤ V*X)
    (budget : U+V < M*X) : 0 < (a+b+c).re := by
  have br := (neg_le_abs b.re).trans (Complex.abs_re_le_norm b)
  have cr := (neg_le_abs c.re).trans (Complex.abs_re_le_norm c)
  have strict := mul_lt_mul_of_pos_right budget hx
  simp only [Complex.add_re]
  nlinarith only [br,cr,ha,hb,hc,strict]

private theorem large_height {N : ℕ} (hN : 2^10000 ≤ N) : 1000 ≤ logHeight N := by
  have hn : 0 < N := (pow_pos (by decide : 0 < 2) 10000).trans_le hN
  have direct := analytic_overlap.trans_le (show (2:ℝ)^10000 ≤ N by exact_mod_cast hN)
  have gt := (Real.lt_log_iff_exp_lt (by exact_mod_cast hn : 0<(N:ℝ))).2 direct
  unfold logHeight
  linarith

private theorem density_height (N : ℕ) (hn : 0<N) :
    Real.exp (6*(1-(5/6:ℝ)^22)*logHeight N)/(4*6^6) < ((smallValues N).card:ℝ) := by
  have density := smallValues_density N hn
  rw [Real.rpow_def_of_pos (by exact_mod_cast hn : 0<(N:ℝ))] at density
  have ex : Real.log (N:ℝ)*(1-(5/6:ℝ)^22) = 6*(1-(5/6:ℝ)^22)*logHeight N := by
    unfold logHeight; ring
  rwa [ex] at density

/-- The density estimate and the two minor-arc budgets make the integral positive
as soon as the three arc estimates hold. -/
theorem positivity_of_arc_bounds {N P : ℕ} (hN : 2^10000 ≤ N) (a : ArcBounds N P) :
    0 < (∫ α in (0:ℝ)..1, fullIntegrand N P α).re := by
  have hn : 0 < N := (pow_pos (by decide : 0 < 2) 10000).trans_le hN
  have hx := large_height hN
  let X := ((smallValues N).card : ℝ)
  have density := density_height N hn
  have x_pos : 0 < X := lt_trans (by positivity) density
  have sub12 : a.major ∪ a.middle ⊆ Set.Ioc 0 1 := a.cover ▸ Set.subset_union_left
  have sub1 : a.major ⊆ Set.Ioc 0 1 := Set.subset_union_left.trans sub12
  have sub2 : a.middle ⊆ Set.Ioc 0 1 := Set.subset_union_right.trans sub12
  have sub3 : a.minor ⊆ Set.Ioc 0 1 := a.cover ▸ Set.subset_union_right
  have int {E : Set ℝ} (h : E ⊆ Set.Ioc 0 1) : IntegrableOn (fullIntegrand N P) E :=
    (full_cont N P).integrableOn_Icc.mono_set (h.trans Set.Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_of_le (by norm_num), ← a.cover,
      setIntegral_union a.separate_minor a.minor_measurable (int sub12) (int sub3),
      setIntegral_union a.separate a.middle_measurable (int sub1) (int sub2)]
  exact positive_sum x_pos
    (major_contribution N P _ (sub1.trans Set.Ioc_subset_Icc_self) _ a.major_bound)
    (minor_contribution N P _ a.middle_measurable sub2 _ (by unfold middleUpper; positivity) a.middle_bound)
    (minor_contribution N P _ a.minor_measurable sub3 _ (Real.exp_pos _).le a.minor_bound)
    (numerical_dominance _ _ hx density.le)


section RationalArcs

open MeasureTheory AddCircle Set Finset
open scoped Interval BigOperators

/- The quadrature and integration-by-parts arguments in this section adapt
the seventh-power proofs of @JohannesDav in open-math-agents PR 166322.
Here the polynomial has degree six, the Fourier moment is 19, and the
summation interval includes its positive upper endpoint. -/

/-- Abel's inequality for bounded discrepancy and local variation. -/
theorem abel_discrepancy (n : ℕ) (g w : ℕ → ℂ) (D : ℝ)
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hD : ∀ k ≤ n, ‖∑ j ∈ range k, w j‖ ≤ D)
    (hd : ∀ k < n-1, ‖g (k+1)-g k‖ ≤ B k) :
    ‖∑ i ∈ range n, g i*w i‖ ≤ D*(‖g (n-1)‖ + ∑ k ∈ range n, B k) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD n le_rfl)
  have hab := sum_range_by_parts g w n
  simp only [smul_eq_mul] at hab
  rw [hab]
  calc
    _ ≤ ‖g (n-1)*(∑ i ∈ range n, w i)‖ +
        ‖∑ i ∈ range (n-1), (g (i+1)-g i)*(∑ j ∈ range (i+1), w j)‖ := norm_sub_le _ _
    _ ≤ ‖g (n-1)‖*D + ∑ i ∈ range (n-1), B i*D := by
      apply add_le_add
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hD n le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        rw [norm_mul]
        exact mul_le_mul (hd i hi') (hD _ (by omega)) (norm_nonneg _) (hB i)
    _ ≤ ‖g (n-1)‖*D + ∑ i ∈ range n, B i*D := by
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.sub_le n 1)) (fun i _ _ => mul_nonneg (hB i) hD0))
    _ = _ := by rw [← sum_mul]; ring

/-- Quadrature for a weighted exponential sum. B i bounds variation on the ith
unit subinterval. D bounds the discrepancy of the weights from the mean c
on every initial segment. -/
theorem interval_discrepancy (n : ℕ) (a : ℝ) (f : ℝ → ℂ) (w : ℕ → ℂ)
    (c : ℂ) (D : ℝ) (B : ℕ → ℝ)
    (hB : ∀ i, 0 ≤ B i)
    (hD : ∀ k ≤ n, ‖∑ j ∈ range k, (w j - c)‖ ≤ D)
    (hf : Continuous f)
    (hv : ∀ i < n, ∀ x ∈ Icc (a+i) (a+i+1), ‖f (a+i)-f x‖ ≤ B i) :
    ‖(∑ i ∈ range n, f (a+i)*w i) - c*(∫ x in a..a+n, f x)‖ ≤
      D*‖f (a+(n-1 : ℕ))‖ + (D+‖c‖)*(∑ i ∈ range n, B i) := by
  have disc := abel_discrepancy n (fun i => f (a+i)) (fun j => w j-c) D B hB hD (by
    intro k hk
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← add_assoc, norm_sub_rev]
    exact hv k (by omega) _ ⟨by linarith, le_rfl⟩)
  have quad : ‖(∑ i ∈ range n, f (a+i))-(∫ x in a..a+n, f x)‖ ≤ ∑ i ∈ range n, B i := by
    have combine := intervalIntegral.sum_integral_adjacent_intervals
      (μ := volume) (a := fun i : ℕ => a+i) (n:=n) (fun k _ => hf.intervalIntegrable (a+k) (a+(k+1:ℕ)))
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ, ← add_assoc] at combine
    rw [← combine, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    have iz : f (a+i) = ∫ _ in (a+(i:ℝ))..(a+i+1), f (a+i) := by
      simp [intervalIntegral.integral_const]
    rw [iz, ← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => f (a+i)-f x) (a:=a+i) (b:=a+i+1) (C:=B i) (by
        intro x hx
        rw [uIoc_of_le (by linarith)] at hx
        exact hv i (mem_range.mp hi) x ⟨hx.1.le, hx.2⟩)
    simpa using h
  have hid : (∑ i ∈ range n, f (a+i)*w i)-c*(∫ x in a..a+n, f x) =
      (∑ i ∈ range n, f (a+i)*(w i-c)) +
        c*((∑ i ∈ range n, f (a+i))-(∫ x in a..a+n, f x)) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [hid]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ D*(‖f (a+(n-1:ℕ))‖+∑ i ∈ range n, B i) + ‖c‖*(∑ i ∈ range n, B i) := by
      rw [norm_mul]; exact add_le_add disc (mul_le_mul_of_nonneg_left quad (norm_nonneg _))
    _ = _ := by ring


theorem periodic_prefix_bound (q : ℕ) (hq : 0 < q)
    (w : ℕ → ℂ) (hw : Function.Periodic w q) (c : ℂ)
    (hc : ∑ i ∈ range q, (w i-c) = 0)
    (h1 : ∀ i, ‖w i‖ ≤ 1) (hc1 : ‖c‖ ≤ 1) (k : ℕ) :
    ‖∑ i ∈ range k, (w i-c)‖ ≤ 2*q := by
  let G (j : ℕ) : ℂ := ∑ i ∈ range j, (w i-c)
  have hp : Function.Periodic G q := by
    intro j
    dsimp [G]
    rw [Nat.add_comm j q, sum_range_add, hc, zero_add]
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm q i, hw i]
  change ‖G k‖ ≤ _
  rw [← hp.map_mod_nat k]
  calc
    _ ≤ ∑ i ∈ range (k%q), ‖w i-c‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (k%q), (2:ℝ) := by
      apply sum_le_sum; intro i _
      exact (norm_sub_le _ _).trans (by linarith [h1 i])
    _ ≤ 2*(q:ℝ) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hh : ((k%q : ℕ):ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt k hq).le
      linarith

private theorem unit_chord (u v : ℝ) :
    ‖Complex.exp (Complex.I*u)-Complex.exp (Complex.I*v)‖ ≤ |u-v| := by
  have h : Complex.exp (Complex.I*u)-Complex.exp (Complex.I*v) =
      Complex.exp (Complex.I*v)*(Complex.exp (Complex.I*(u-v:ℝ))-1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Complete-sum approximation for a sixth-power phase on an arbitrary interval
with nonnegative endpoints, written with the angular frequency θ in radians. -/
theorem sixth_periodic_approx (q n : ℕ) (hq : 0<q) (a θ : ℝ) (ha : 0 ≤ a)
    (w : ℕ → ℂ) (hw : Function.Periodic w q) (c : ℂ)
    (hc : ∑ i ∈ range q, (w i-c) = 0)
    (h1 : ∀ i, ‖w i‖ ≤ 1) (hc1 : ‖c‖ ≤ 1) :
    ‖(∑ i ∈ range n, Complex.exp (Complex.I*(θ*(a+i)^6 : ℝ))*w i) -
      c*(∫ x in a..a+n, Complex.exp (Complex.I*(θ*x^6 : ℝ)))‖ ≤
      2*q + (2*q+1)*|θ| *((a+n)^6-a^6) := by
  let B (i:ℕ) : ℝ := |θ| *((a+i+1)^6-(a+i)^6)
  have hB (i : ℕ) : 0 ≤ B i := by
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity : 0 ≤ a+i) (by linarith : a+i ≤ a+i+1) 6))
  have hvar (i:ℕ) (_hi : i<n) (x : ℝ) (hx : x ∈ Icc (a+i) (a+i+1)) :
      ‖Complex.exp (Complex.I*(θ*(a+i)^6 : ℝ)) -
       Complex.exp (Complex.I*(θ*x^6 : ℝ))‖ ≤ B i := by
    apply (unit_chord _ _).trans
    have h0 : 0 ≤ a+i := by positivity
    have hpow : (a+i)^6 ≤ x^6 := by gcongr; exact hx.1
    have hx0 : 0 ≤ x := h0.trans hx.1
    have hu : x^6 ≤ (a+i+1)^6 := by gcongr; exact hx.2
    rw [← mul_sub, abs_mul, abs_of_nonpos (sub_nonpos.mpr hpow)]
    dsimp [B]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); linarith
  have hs (k : ℕ) : ∑ i ∈ range k, B i = |θ| *((a+k)^6-a^6) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; dsimp [B]; push_cast; ring
  have hh := interval_discrepancy n a (fun x => Complex.exp (Complex.I*(θ*x^6 : ℝ)))
    w c (2*q) B hB (fun k _ => periodic_prefix_bound q hq w hw c hc h1 hc1 k)
    (by fun_prop) hvar
  rw [Complex.norm_exp_I_mul_ofReal, mul_one, hs] at hh
  apply hh.trans
  have hn : 0 ≤ |θ| *((a+n)^6-a^6) := by rw [← hs]; exact sum_nonneg fun i _ => hB i
  calc
    _ ≤ 2*q + (2*q+1)*(|θ| *((a+n)^6-a^6)) := by gcongr
    _ = _ := by ring


/-- The complete normalized sum of a periodic weight. -/
noncomputable def cycleMean (q : ℕ) (v : ℕ → ℂ) : ℂ :=
  (∑ i ∈ range q, v i) / q

theorem shifted_cycle_sum (q a : ℕ) (v : ℕ → ℂ) (hv : Function.Periodic v q) :
    ∑ i ∈ range q, v (a+i) = ∑ i ∈ range q, v i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have same := sum_range_succ' (fun j => v (a+j)) q
    rw [sum_range_succ, hv a] at same
    have align (i : ℕ) : a+(i+1)=a+1+i := by omega
    calc
      ∑ i ∈ range q, v (a+1+i) = ∑ i ∈ range q, v (a+(i+1)) :=
        sum_congr rfl fun i _ => congrArg v (align i).symm
      _ = ∑ i ∈ range q, v (a+i) := by
        apply add_right_cancel (b := v a)
        simpa only [Nat.add_zero] using same.symm
      _ = _ := ih

/-- The right-hand complete sum has no dependence on the starting point of the interval. -/
theorem complete_weight_approx (q a n : ℕ) (hq : 0<q) (θ : ℝ)
    (v : ℕ → ℂ) (hv : Function.Periodic v q) (h1 : ∀ i, ‖v i‖ ≤ 1) :
    ‖(∑ i ∈ range n, Complex.exp (Complex.I*(θ*((a:ℝ)+i)^6 : ℝ))*v (a+i)) -
      cycleMean q v*(∫ x in (a:ℝ)..a+n, Complex.exp (Complex.I*(θ*x^6 : ℝ)))‖ ≤
      2*q + (2*q+1)*|θ| *(((a:ℝ)+n)^6-(a:ℝ)^6) := by
  apply sixth_periodic_approx q n hq (a:ℝ) θ (by positivity) (fun i => v (a+i)) _ (cycleMean q v)
  · simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, shifted_cycle_sum q a v hv,
      cycleMean]
    have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp; simp
  · exact fun i => h1 _
  · rw [cycleMean, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))).mpr
    calc
      _ ≤ ∑ i ∈ range q, ‖v i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range q, 1 := sum_le_sum fun i _ => h1 i
      _ = _ := by simp
  · intro i
    exact (congrArg v (by omega : a+(i+q)=(a+i)+q)).trans (hv _)


/-- Sixth-power phase with frequency in cycles per unit. -/
noncomputable def phase6 (α x : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*α*x^6 : ℝ))

theorem rational_period (r : ℤ) (q : ℕ) (hq : 0<q) :
    Function.Periodic (fun i : ℕ => phase6 (r/q) i) q := by
  intro i
  let d : ℕ := 6*i^5+15*i^4*q+20*i^3*q^2+15*i^2*q^3+6*i*q^4+q^5
  have hz : ((i:ℝ)+q)^6 = (i:ℝ)^6+q*d := by dsimp [d]; push_cast; ring
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  dsimp only [phase6]
  rw [Nat.cast_add, hz]
  have he : Complex.I*((2*Real.pi*((r:ℝ)/q)*((i:ℝ)^6+q*d):ℝ):ℂ) =
      Complex.I*((2*Real.pi*((r:ℝ)/q)*(i:ℝ)^6:ℝ):ℂ) +
        ((r*(d:ℤ):ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
    push_cast; field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

noncomputable def completeSixth (q : ℕ) (r : ℤ) : ℂ :=
  cycleMean q fun i => phase6 ((r:ℝ)/q) i

/-- Explicit major arc approximation for an actual shifted Weyl sum, in cycles. -/
theorem weyl_approx (q a n : ℕ) (r : ℤ) (β : ℝ) (hq : 0<q) :
    ‖(∑ i ∈ range n, phase6 (r/q+β) (a+i)) -
      completeSixth q r * (∫ x in (a:ℝ)..a+n, phase6 β x)‖ ≤
      2*q+(2*q+1)*|2*Real.pi*β| *(((a:ℝ)+n)^6-(a:ℝ)^6) := by
  have h := complete_weight_approx q a n hq (2*Real.pi*β)
    (fun i => phase6 (r/q) i) (rational_period r q hq)
    (fun i => (Complex.norm_exp_I_mul_ofReal _).le)
  convert h using 3
  apply sum_congr rfl
  intro i _
  dsimp [phase6]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring
  rfl


noncomputable def sixthPhase (θ x : ℝ) : ℂ := Complex.exp (Complex.I*(θ*x^6 : ℝ))

private theorem phase_deriv (θ x : ℝ) : HasDerivAt (sixthPhase θ)
    ((Complex.I*(6*θ:ℝ))*(x:ℂ)^5 * sixthPhase θ x) x := by
  have hf := (((hasDerivAt_pow 6 x).const_mul θ).ofReal_comp.const_mul Complex.I).cexp
  apply hf.congr_deriv
  dsimp [sixthPhase]; push_cast; ring

private theorem weight_deriv (x : ℝ) (hx : 0<x) :
    HasDerivAt (fun y : ℝ => 1/y^5) (-5/x^6) x := by
  have h := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_pow 5 x) (by positivity)
  apply h.congr_deriv
  norm_num; field_simp

theorem sixth_tail (θ h : ℝ) (hp : 0<h) (h1 : h≤1) :
    (6*|θ|) * ‖∫ x in h..1, sixthPhase θ x‖ ≤ 2/h^5 := by
  let F := sixthPhase θ
  let C : ℂ := Complex.I*(6*θ:ℝ)
  let U (x : ℝ) : ℝ := 1/x^5
  let V (x : ℝ) : ℝ := -5/x^6
  have hpos (x : ℝ) (hx : x ∈ [[h,1]]) : 0<x := by
    rw [uIcc_of_le h1] at hx
    exact hp.trans_le hx.1
  have wder (x : ℝ) (hx : x ∈ [[h,1]]) : HasDerivAt U (V x) x :=
    weight_deriv x (hpos x hx)
  have vi : ContinuousOn V [[h,1]] := by
    apply continuousOn_const.div (continuous_id.pow 6).continuousOn
    intro x hx; exact pow_ne_zero _ (hpos x hx).ne'
  have fnorm (x : ℝ) : ‖F x‖=1 := Complex.norm_exp_I_mul_ofReal _
  have fi : Continuous F := by change Continuous (fun x : ℝ => Complex.exp (Complex.I*(θ*x^6:ℝ))); fun_prop
  have di : Continuous (fun x : ℝ => C*(x:ℂ)^5*F x) := by fun_prop
  have ip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => (wder x hx).ofReal_comp) (fun x _ => phase_deriv θ x)
    (Complex.continuous_ofReal.comp_continuousOn vi).intervalIntegrable
    (di.intervalIntegrable h 1)
  have lhs : C*(∫ x in h..1, F x) =
      ∫ x in h..1, (U x:ℂ)*(C*(x:ℂ)^5*F x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hn : (x:ℂ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
    dsimp only
    simp [U]; field_simp
  have err : ‖∫ x in h..1, (V x:ℂ)*F x‖ ≤ U h-U 1 := by
    apply (intervalIntegral.norm_integral_le_integral_norm h1).trans
    have hv : ∫ x in h..1, ‖(V x:ℂ)*F x‖ = ∫ x in h..1, -(V x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fnorm, mul_one]
      apply abs_of_nonpos
      dsimp [V]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (hpos x hx).le _)
    rw [hv, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt wder
      vi.intervalIntegrable]; linarith
  have hu (x : ℝ) (hx : 0 < x) : ‖(U x:ℂ)*F x‖ = U x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fnorm, mul_one]
    dsimp [U]; rw [abs_of_nonneg (by positivity)]
  have hv : ‖C * ∫ x in h..1, F x‖ ≤ U 1+U h+(U h-U 1) := by
    change (∫ (x : ℝ) in h..1, ↑(U x) * (C * ↑x ^ 5 * F x)) = _ at ip
    rw [lhs, ip]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (by rw [hu 1 one_pos, hu h hp])) err)
  have cn : ‖C‖=6*|θ| := by simp [C]
  rw [norm_mul, cn] at hv
  dsimp [U] at hv
  change 6*|θ| * ‖∫ x in h..1, F x‖ ≤ _
  linarith [show 2/h^5=1/h^5+1/h^5 by ring]


theorem sixth_integral_split (θ h : ℝ) (hp : 0<h) (h1 : h≤1) (scale : 1 ≤ |θ| *h^6) :
    ‖∫ x in (0:ℝ)..1, sixthPhase θ x‖ ≤ 2*h := by
  have fi : Continuous (sixthPhase θ) := by
    change Continuous (fun x : ℝ => Complex.exp (Complex.I*(θ*x^6:ℝ))); fun_prop
  have head : ‖∫ x in (0:ℝ)..h, sixthPhase θ x‖ ≤ h := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=h) (C:=1) (f:=sixthPhase θ)
      (fun x _ => (Complex.norm_exp_I_mul_ofReal (θ*x^6)).le)
    simpa [abs_of_pos hp] using H
  have ht := sixth_tail θ h hp h1
  have tpos : 0 < |θ| := by
    rcases (abs_nonneg θ).eq_or_lt with hz | hz
    · rw [← hz, zero_mul] at scale; linarith
    · exact hz
  have tail : ‖∫ x in h..1, sixthPhase θ x‖ ≤ h := by
    apply le_of_mul_le_mul_left (a := 6*|θ|) _ (by positivity)
    apply ht.trans
    apply (div_le_iff₀ (by positivity : 0<h^5)).mpr
    nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (fi.intervalIntegrable (0:ℝ) h)
    (fi.intervalIntegrable h 1)]
  exact (norm_add_le _ _).trans (by linarith)

theorem sixth_integral_decay (t : ℝ) (ht : 1 ≤ |t|) :
    ‖∫ x in (0:ℝ)..1, sixthPhase (2*Real.pi*t) x‖ ≤ 2*|t| ^ (-(6:ℝ)⁻¹) := by
  have ht0 : 0 < |t| := by linarith
  apply sixth_integral_split
  · positivity
  · exact Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  · have he : (|t| ^ (-(6:ℝ)⁻¹)) ^ 6 = |t|⁻¹ := by
      rw [← Real.rpow_mul_natCast ht0.le]
      norm_num [Real.rpow_neg ht0.le]
    rw [he, abs_mul, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one, abs_of_pos (by positivity)]
    linarith [Real.pi_gt_three]


noncomputable def broadIntegral (t : ℝ) : ℂ := ∫ x in (0:ℝ)..1, sixthPhase (2*Real.pi*t) x

theorem broad_continuous : Continuous broadIntegral := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ℝ × ℝ => Complex.exp (Complex.I*(2*Real.pi*p.1*p.2^6:ℝ)))
  fun_prop

/-- Both tails, integrated over the positive frequency variable after reflection. -/
theorem broad_tail_moment_int (T : ℝ) (hT : 1 ≤ T) :
    IntegrableOn (fun u => ‖broadIntegral u‖^19 + ‖broadIntegral (-u)‖^19) (Ioi T) ∧
    ∫ u in Ioi T, (‖broadIntegral u‖^19 + ‖broadIntegral (-u)‖^19) ≤
      (2:ℝ)^19 * T^(-(13:ℝ)/6) := by
  have tp : 0 < T := by linarith
  let g (x : ℝ) := 2*(2:ℝ)^19*x^(-(19:ℝ)/6)
  let f (x : ℝ) := ‖broadIntegral x‖^19+‖broadIntegral (-x)‖^19
  have bound (x:ℝ) (hx : x ∈ Ioi T) : f x ≤ g x := by
    have h : 1 ≤ x := hT.trans (le_of_lt hx)
    have hpos : 0 ≤ x := by linarith
    have plus := sixth_integral_decay x (by rwa [abs_of_nonneg hpos])
    have minus := sixth_integral_decay (-x) (by rwa [abs_neg, abs_of_nonneg hpos])
    rw [abs_of_nonneg hpos] at plus
    rw [abs_neg, abs_of_nonneg hpos] at minus
    change ‖broadIntegral x‖ ≤ _ at plus
    change ‖broadIntegral (-x)‖ ≤ _ at minus
    have z : (2*x^(-(6:ℝ)⁻¹))^19 = (2:ℝ)^19*x^(-(19:ℝ)/6) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hpos]; norm_num
    dsimp [f,g]
    have hp := pow_le_pow_left₀ (norm_nonneg _) plus 19
    have hm := pow_le_pow_left₀ (norm_nonneg _) minus 19
    rw [z] at hp hm; linarith
  have hg : IntegrableOn g (Ioi T) := (integrableOn_Ioi_rpow_of_lt
      (by norm_num : -(19:ℝ)/6 < -1) tp).const_mul _
  have fc : Continuous f := broad_continuous.norm.pow 19 |>.add
    ((broad_continuous.comp continuous_neg).norm.pow 19)
  have hf : IntegrableOn f (Ioi T) := hg.mono' fc.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f x by dsimp [f]; positivity)]
    exact bound x hx)
  refine ⟨hf,?_⟩
  change (∫ x in Ioi T, f x) ≤ _
  apply (setIntegral_mono_on hf hg measurableSet_Ioi bound).trans
  dsimp [g]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) tp]
  have ex : -(19:ℝ)/6+1 = -(13:ℝ)/6 := by norm_num
  rw [ex]
  have pos := Real.rpow_nonneg tp.le (-(13:ℝ)/6)
  linarith

theorem broad_tail_moment (T : ℝ) (hT : 1 ≤ T) :
    ∫ u in Ioi T, (‖broadIntegral u‖^19 + ‖broadIntegral (-u)‖^19) ≤
        (2:ℝ)^19 * T^(-(13:ℝ)/6) := (broad_tail_moment_int T hT).2

private theorem phase6_eq_fourier (α : ℝ) (x : ℕ) :
    phase6 α x = fourier ((x:ℤ)^6) (α : AddCircle (1:ℝ)) := by
  rw [fourier_coe_apply]
  dsimp [phase6]; congr 1; push_cast; ring

theorem completeSixth_norm (q : ℕ) (r : ℤ) (hq : 0<q) :
    ‖completeSixth q r‖ ≤ 1 := by
  rw [completeSixth, cycleMean, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))).mpr
  calc
    _ ≤ ∑ i ∈ range q, ‖phase6 (r/q) i‖ := norm_sum_le _ _
    _ = _ := by simp only [show ∀ i : ℕ, ‖phase6 (r/q) i‖ = 1 from fun _ =>
                             Complex.norm_exp_I_mul_ofReal _, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]

private theorem scaled_integral (P t : ℝ) (hP : 0<P) :
    ∫ x in (0:ℝ)..P, phase6 (t/P^6) x = (P:ℂ)*broadIntegral t := by
  have hc := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (phase6 (t/P^6)) P
  simp only [mul_zero, mul_one] at hc
  rw [← hc, Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [phase6,broadIntegral,sixthPhase]
  congr 1; push_cast
  have hp' : (P:ℂ)≠0 := by exact_mod_cast hP.ne'
  field_simp

/-- Approximation on a rational arc for the exact positive-base sum used in
the representation count, with the scale P and frequency displacement t/P⁶. -/
theorem broad_rational_approx (P q : ℕ) (r : ℤ) (t : ℝ) (hq : 0<q) (hp : 0<P) :
    ‖broadSum P (((r:ℝ)/q+t/(P:ℝ)^6 : ℝ) : Circle) / (P:ℂ) -
        completeSixth q r * broadIntegral t‖ ≤
      (2+2*q+(2*q+1)*(2*Real.pi)*|t|)/(P:ℝ) := by
  let α : ℝ := r/q+t/(P:ℝ)^6
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  have hc : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := weyl_approx q 0 P r (t/(P:ℝ)^6) hq
  simp only [Nat.cast_zero, zero_add, zero_pow (by decide : 6 ≠ 0), sub_zero] at h
  rw [scaled_integral (P:ℝ) t hp'] at h
  have normerr : |2*Real.pi*(t/(P:ℝ)^6)| *(P:ℝ)^6 = (2*Real.pi)*|t| := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0<2*Real.pi),
        abs_of_pos (by positivity : 0<(P:ℝ)^6)]
    field_simp
  rw [mul_assoc (2*(q:ℝ)+1), normerr] at h
  let F (i : ℕ) := phase6 α i
  let U := ∑ x ∈ range P, F x
  let V := completeSixth q r * broadIntegral t
  have at_zero : F 0 = 1 := by simp [F, phase6]
  have at_P : ‖F P‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have endpoints : broadSum P (α : Circle) = U + F P - 1 := by
    unfold broadSum
    simp_rw [← phase6_eq_fourier]
    change (∑ x ∈ Finset.Icc 1 P, F x) = _
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega : 1≤P+1),
      sum_range_succ, sum_range_one, at_zero]
  change ‖broadSum P (α : Circle)/(P:ℂ)-V‖ ≤ _
  have id : broadSum P (α : Circle)/(P:ℂ)-V =
      ((U-completeSixth q r*((P:ℂ)*broadIntegral t))+(F P-1))/(P:ℂ) := by
    rw [endpoints]; dsimp only [V]; field_simp; ring
  rw [id, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ hp'.le
  apply (norm_add_le _ _).trans
  have h' : ‖U-completeSixth q r*((P:ℂ)*broadIntegral t)‖ ≤
      2*q + (2*q+1)*(2*Real.pi)*|t| := by
    simpa only [U, F, α, mul_assoc, Complex.ofReal_natCast] using h
  have he := norm_sub_le (F P) (1:ℂ)
  rw [at_P, norm_one] at he
  linarith

end RationalArcs


namespace Arithmetic

open MeasureTheory AddCircle Finset

/- The CRT, finite-field Plancherel and stationary-phase arguments adapt
@JohannesDav's degree-seven work in PR 166322. For degree six the bad primes
are 2 and 3. A square-zero shift gives uniform cancellation from level four
at both primes. -/

section

noncomputable def sixthB (q a : ℕ) : ℂ :=
  (q:ℂ)⁻¹ * ∑ x ∈ Finset.range q,
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(a*x^6:ℕ)/(q:ℂ))


theorem zmod_sum_range {q : ℕ} [NeZero q] {A : Type*} [AddCommMonoid A] (f : ZMod q → A) :
    ∑ x : ZMod q, f x = ∑ x ∈ Finset.range q, f x := by
  classical
  apply Finset.sum_nbij' ZMod.val (fun x : ℕ => (x:ZMod q))
  · intro x _; exact Finset.mem_range.mpr x.val_lt
  · intro _ _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro x hx; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)
  · intro x _; rw [ZMod.natCast_zmod_val]

theorem sixthB_eq {q : ℕ} [NeZero q] (a : ℕ) :
    sixthB q a = (q:ℂ)⁻¹ * ∑ x : ZMod q, ZMod.stdAddChar ((a:ZMod q)*x^6) := by
  rw [sixthB,zmod_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.stdAddChar_apply,ZMod.toCircle_natCast]

theorem sixthB_one (a : ℕ) : sixthB 1 a = 1 := by simp [sixthB]

theorem shifted_primitive {q : ℕ} [NeZero q] {a : ℕ} (hc : a.Coprime q) :
    (ZMod.stdAddChar.mulShift (a:ZMod q)).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro x h
  rw [AddChar.mulShift_apply, (ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff] at h
  apply ((ZMod.isUnit_iff_coprime a q).mpr hc).mul_left_cancel
  simpa using h

end

section

private def joinRes {m n : ℕ} (u : ZMod m × ZMod n) : ZMod (m*n) :=
  ↑(n*u.1.val+m*u.2.val)

private theorem join_bij {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) :
    Function.Bijective (@joinRes m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,by simp [ZMod.card]⟩
  intro u v huv
  change (↑(n*u.1.val+m*u.2.val) : ZMod (m*n)) = ↑(n*v.1.val+m*v.2.val) at huv
  have he := (ZMod.natCast_eq_natCast_iff ..).mp huv
  apply Prod.ext
  · have h := he.of_dvd (dvd_mul_right m n)
    have hv : m*u.2.val ≡ m*v.2.val [MOD m] := by simp [Nat.ModEq]
    exact ZMod.val_injective m ((Nat.ModEq.cancel_left_of_coprime hc (hv.add_right_cancel h)).eq_of_lt_of_lt u.1.val_lt v.1.val_lt)
  · have h := he.of_dvd (dvd_mul_left n m)
    have hv : n*u.1.val ≡ n*v.1.val [MOD n] := by simp [Nat.ModEq]
    exact ZMod.val_injective n ((Nat.ModEq.cancel_left_of_coprime hc.symm (hv.add_left_cancel h)).eq_of_lt_of_lt u.2.val_lt v.2.val_lt)

private theorem char_at {q : ℕ} [NeZero q] (a k : ℕ) :
    ZMod.stdAddChar ((a : ZMod q)*(k : ZMod q)^6) =
     Complex.exp (2*(Real.pi:ℂ)*Complex.I*(a*k^6 : ℕ)/q) := by
  rw [← Nat.cast_pow,← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast]

private theorem char_factor {m n : ℕ} [NeZero m] [NeZero n] (a i : ℕ) :
    ZMod.stdAddChar ((a : ZMod (m*n))*(↑(n*i) : ZMod (m*n))^6) =
    ZMod.stdAddChar ((↑(a*n^5): ZMod m)*(i : ZMod m)^6) := by
  rw [char_at,char_at]
  congr 1
  push_cast
  field_simp

private theorem char_factor' {m n : ℕ} [NeZero m] [NeZero n] (a i : ℕ) :
    ZMod.stdAddChar ((a : ZMod (m*n))*(↑(m*i) : ZMod (m*n))^6) =
    ZMod.stdAddChar ((↑(a*m^5): ZMod n)*(i : ZMod n)^6) := by
  rw [char_at,char_at]
  congr 1
  push_cast
  field_simp

private theorem join_formula {m n : ℕ} [NeZero m] [NeZero n] (a : ℕ) (u : ZMod m × ZMod n) :
    ZMod.stdAddChar ((a : ZMod (m*n))*(joinRes u)^6) =
      ZMod.stdAddChar ((↑(a*n^5): ZMod m)*u.1^6) * ZMod.stdAddChar ((↑(a*m^5):ZMod n)*u.2^6) := by
  let x : ZMod (m*n) := ↑(n*u.1.val)
  let y : ZMod (m*n) := ↑(m*u.2.val)
  have hxy : x*y=0 := by
    dsimp [x,y]
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact ⟨u.1.val*u.2.val,by ring⟩
  have hpow : (x+y)^6 = x^6+y^6 := by
    linear_combination
      (6*x^4+15*x^3*y+20*x^2*y^2+15*x*y^3+6*y^4)*hxy
  have hj : joinRes u = x+y := Nat.cast_add .. 
  rw [hj,hpow,mul_add, ZMod.stdAddChar.map_add_eq_mul]
  dsimp only [x,y]
  rw [char_factor,char_factor',ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

/-- Chinese remainder identity with coprime numerators carried explicitly. -/
theorem sixthB_mul {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n) (a : ℕ) :
    sixthB (m*n) a = sixthB m (a*n^5)*sixthB n (a*m^5) := by
  simp only [sixthB_eq,Nat.cast_mul,mul_inv_rev]
  have hh := Fintype.sum_bijective _ (join_bij hc)
    (fun u => ZMod.stdAddChar ((a:ZMod (m*n))*(joinRes u)^6))
    (fun x : ZMod (m*n) => ZMod.stdAddChar ((a:ZMod (m*n))*x^6)) (fun _ => rfl)
  rw [← hh,Fintype.sum_prod_type]
  simp_rw [join_formula, ← Finset.mul_sum, ← Finset.sum_mul]
  push_cast
  ring

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Cardinality of each sixth-power fiber is at most six. -/
theorem sixth_fiber_bound (b : K) :
    (Finset.univ.filter (fun x : K => x^6=b)).card ≤ 6 := by
  classical
  have he : Finset.univ.filter (fun x : K => x^6=b) =
      (Polynomial.nthRoots 6 b).toFinset := by
    ext x
    simp [Polynomial.mem_nthRoots (by decide : 0<6)]
  rw [he]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 b)

def transform (ψ : AddChar K ℂ) (w : K → ℝ) (a : K) : ℂ :=
  ∑ x : K, (w x : ℂ)*ψ (a*x)

omit [DecidableEq K] in
private theorem prod_transform (ψ : AddChar K ℂ) (w : K → ℝ) (a : K) :
    transform ψ w a * (starRingEnd ℂ) (transform ψ w a) =
    ∑ x : K, ∑ y : K, (w x * w y : ℝ) * ψ (a*(x-y)) := by
  simp only [transform,map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum,
    ← ψ.map_neg_eq_conj,Complex.ofReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_sub, sub_eq_add_neg, ψ.map_add_eq_mul]
  ring

theorem finite_plancherel {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (w : K → ℝ) :
    ∑ a : K, ‖transform ψ w a‖^2 = Fintype.card K * ∑ x : K, w x^2 := by
  apply Complex.ofReal_inj.mp
  push_cast
  have hh (a : K) : ((‖transform ψ w a‖ : ℝ) : ℂ)^2 =
      ∑ x : K, ∑ y : K, (w x * w y : ℝ) * ψ (a*(x-y)) := by
    rw [← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,prod_transform]
  simp_rw [hh]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : K, ∑ y : K, (w x*w y : ℝ) * ∑ a : K, ψ (a*(x-y)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [AddChar.sum_mulShift _ hψ, sub_eq_zero]
      simp [mul_ite,Finset.mul_sum, pow_two,mul_comm]


def count6 (z : K) : ℕ := (Finset.univ.filter (fun x : K => x^6=z)).card

private theorem count6_sum {A : Type*} [AddCommMonoid A] (f : K → A) :
    ∑ z : K, count6 z • f z = ∑ x : K, f (x^6) := by
  classical
  calc
    _ = ∑ z : K, ∑ x ∈ Finset.univ.filter (fun x : K => x^6=z), f (x^6) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [count6, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

def weight6 (x : K) : ℝ := count6 x - 1

theorem weight6_energy : ∑ x : K, weight6 x ^ 2 ≤ 5 * ((Fintype.card K : ℝ)-1) := by
  classical
  have hzero : count6 (0 : K) = 1 := by
    have h : Finset.univ.filter (fun x : K => x^6=0) = {0} := by ext; simp
    rw [count6,h,Finset.card_singleton]
  have hcount : ∑ x : K, (count6 x : ℝ) = Fintype.card K := by
    simpa using (count6_sum (fun _ : K => (1 : ℝ)))
  calc
    _ ≤ ∑ x : K, (4*(count6 x : ℝ)+1-if x=0 then 5 else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x=0
      · subst x; norm_num [weight6,hzero]
      · rw [if_neg hx,weight6]
        have hu : (count6 x : ℝ) ≤ 6 := by exact_mod_cast sixth_fiber_bound x
        have hn : (0 : ℝ) ≤ count6 x := by positivity
        nlinarith [mul_nonneg hn (sub_nonneg.mpr hu)]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
      simp
      ring


def powSum (ψ : AddChar K ℂ) (a : K) : ℂ := ∑ x : K, ψ (a*x^6)

private theorem transform_weight {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (a : K) :
    transform ψ weight6 a = powSum ψ a - if a=0 then Fintype.card K else 0 := by
  simp only [transform, weight6, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul,
    Finset.sum_sub_distrib]
  congr 1
  · simpa [nsmul_eq_mul,powSum] using count6_sum (fun x : K => ψ (a*x))
  · simpa only [mul_comm a] using AddChar.sum_mulShift a hψ

private theorem weight_bilinear {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    ∑ a : K, (weight6 a : ℂ)* transform ψ weight6 a =
      ((Fintype.card K : ℂ)-1)*powSum ψ 1 := by
  classical
  have hzero : count6 (0 : K) = 1 := by
    have h : Finset.univ.filter (fun x : K => x^6=0) = {0} := by ext; simp
    rw [count6,h,Finset.card_singleton]
  have h1 : ∑ a : K, powSum ψ a = Fintype.card K := by
    unfold powSum; rw [Finset.sum_comm]
    simp_rw [AddChar.sum_mulShift _ hψ]
    simp
  have h2 (x : K) (hx : x≠0) : powSum ψ (x^6) = powSum ψ 1 := by
    simp only [powSum,one_mul,← mul_pow]
    exact Fintype.sum_bijective _ (mulLeft_bijective₀ x hx) _ _ (fun _ => rfl)
  have h3 : ∑ x : K, powSum ψ (x^6) =
      (Fintype.card K : ℂ) + ((Fintype.card K : ℂ)-1)*powSum ψ 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have hz : powSum ψ ((0:K)^6) = Fintype.card K := by simp [powSum]
    rw [hz]
    congr 1
    rw [Finset.sum_congr rfl (fun x hx => h2 x (Finset.mem_erase.mp hx).1),Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance),Nat.cast_one]
  calc
    _ = (∑ a : K, (count6 a : ℂ)*powSum ψ a) - ∑ a : K, powSum ψ a := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [transform_weight hψ]
      by_cases ha : a=0
      · subst a; simp [weight6,hzero]
      · simp [ha,weight6,sub_mul]
    _ = _ := by
      have hc := count6_sum (powSum ψ)
      simp only [nsmul_eq_mul] at hc
      rw [hc,h1,h3]
      ring

/-- An elementary prime-level Gauss bound from a centered bilinear sum and Plancherel.
Every fiber of the sixth-power map has at most six elements. -/
theorem sixth_gauss_bound {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) :
    ‖∑ x : K, ψ (x^6)‖ ≤ 5*Real.sqrt (Fintype.card K) := by
  classical
  let E := ∑ x : K, weight6 x ^ 2
  have he : 0≤E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsize : (1:ℝ)<Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hnorm : ((Fintype.card K : ℝ)-1)*‖powSum ψ 1‖ ≤ Real.sqrt (Fintype.card K)*E := by
    calc
      _ = ‖((Fintype.card K : ℂ)-1)*powSum ψ 1‖ := by
        rw [norm_mul]
        have hc : ((Fintype.card K : ℂ)-1) = (((Fintype.card K : ℝ)-1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ ∑ a : K, ‖weight6 a‖ * ‖transform ψ weight6 a‖ := by
        rw [← weight_bilinear hψ]
        simpa only [norm_mul,Complex.norm_real] using
          (norm_sum_le (Finset.univ : Finset K) (fun a => (weight6 a : ℂ)*transform ψ weight6 a))
      _ ≤ Real.sqrt (∑ a : K, ‖weight6 a‖^2) *
            Real.sqrt (∑ a : K, ‖transform ψ weight6 a‖^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by
        simp_rw [Real.norm_eq_abs,sq_abs]
        rw [finite_plancherel hψ,Real.sqrt_mul (by positivity : 0≤(Fintype.card K : ℝ))]
        change E.sqrt * ((Fintype.card K : ℝ).sqrt * E.sqrt) = _
        rw [← mul_assoc, mul_comm E.sqrt, mul_assoc, Real.mul_self_sqrt he]
  have hb : E ≤ 5*((Fintype.card K : ℝ)-1) := weight6_energy
  have h := hnorm.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
  have hf : ‖powSum ψ 1‖ ≤ 5*Real.sqrt (Fintype.card K) := by
    apply (le_of_mul_le_mul_left (a := (Fintype.card K : ℝ)-1) _ (by linarith))
    convert h using 1; ring
  simpa only [powSum,one_mul] using hf

end

section

private theorem sixth_shift {R : Type*} [CommRing R] {h : R}
    (hh : h^2 = 0) (x : R) : (x+h)^6 = x^6+6*h*x^5 := by
  linear_combination (15*x^4+20*x^3*h+15*x^2*h^2+6*x*h^3+h^4)*hh

private theorem slope_shift {R : Type*} [CommRing R] {h : R}
    (hh : h^2 = 0) (x : R) : 6*h*(x+h)^5 = 6*h*x^5 := by
  linear_combination (30*x^4+60*x^3*h+60*x^2*h^2+30*x*h^3+6*h^4)*hh

/-- Stationary-phase cancellation away from the zero derivative for a nilpotent shift. -/
theorem sixth_stationary_sum {n : ℕ} [NeZero n] (ψ : AddChar (ZMod n) ℂ)
    (hp : ψ.IsPrimitive) (h : ZMod n) (hh : h^2 = 0) :
    ∑ x : ZMod n, (if 6*h*x^5 ≠ 0 then ψ (x^6) else 0) = 0 := by
  classical
  let g (x : ZMod n) : ℂ := ψ (x^6) / (ψ (6*h*x^5)-1)
  have step (x : ZMod n) : g (x+h) - g x = if 6*h*x^5 ≠ 0 then ψ (x^6) else 0 := by
    dsimp only [g]
    rw [slope_shift hh, sixth_shift hh, ψ.map_add_eq_mul]
    split_ifs with hc
    · have hn : ψ (6*h*x^5)-1 ≠ 0 := sub_ne_zero.mpr fun he => hc ((hp.zmod_char_eq_one_iff n _).mp he)
      field_simp
    · simp_all
  simp_rw [← step, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Fintype.sum_equiv (Equiv.addRight h) _ _ (by intro x; rfl))

private theorem sum_on_multiples {p q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ)
    (hp : ψ.IsPrimitive) (h : ZMod q) (hh : h^2=0)
    (hc : ∀ x : ZMod q, 6*h*x^5=0 ↔ p ∣ x.val) :
    ∑ x : ZMod q, ψ (x^6) = ∑ x : ZMod q, if p ∣ x.val then ψ (x^6) else 0 := by
  classical
  have hs := sixth_stationary_sum ψ hp h hh
  calc
    _ = (∑ x : ZMod q, if 6*h*x^5 ≠ 0 then ψ (x^6) else 0) +
        ∑ x : ZMod q, (if p ∣ x.val then ψ (x^6) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hd : p ∣ x.val <;> simp [hc,hd]
    _ = _ := by rw [hs,zero_add]

/-- At a prime coprime to six, only multiples of p contribute at level j+2. -/
theorem sixth_sum_prime_pow {p : ℕ} (hprime : p.Prime) (hneq : ¬p ∣ 6) (j : ℕ)
    [NeZero (p^(j+2))] (ψ : AddChar (ZMod (p^(j+2))) ℂ) (hψ : ψ.IsPrimitive) :
    ∑ x : ZMod (p^(j+2)), ψ (x^6) =
      ∑ x : ZMod (p^(j+2)), if p ∣ x.val then ψ (x^6) else 0 := by
  let h : ZMod (p^(j+2)) := ↑(p^(j+1))
  have hpow (b : ℕ) (hb : j+2 ≤ (j+1)*b) : h^b=0 := by
    dsimp [h]
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p hb
  apply sum_on_multiples ψ hψ h (hpow 2 (by omega))
  intro x
  have val : 6*h*x^5 = (((p^(j+1)*(6*x.val^5) : ℕ)) : ZMod (p^(j+2))) := by
    dsimp [h]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [val,ZMod.natCast_eq_zero_iff]
  generalize x.val = v
  rw [show p^(j+2)=p^(j+1)*p by rw [pow_succ],
      Nat.mul_dvd_mul_iff_left (pow_pos hprime.pos _),hprime.dvd_mul]
  constructor
  · rintro (hd|hd)
    · exact (hneq hd).elim
    · exact hprime.dvd_of_dvd_pow hd
  · exact fun hd => Or.inr (dvd_pow hd (by decide : 5≠0))


/-- Above level three, the one factor of p in the derivative at a unit
still permits a cancelling shift when p is 2 or 3. -/
theorem sixth_sum_exceptional {p c : ℕ} (hp : p.Prime) (h6 : 6=p*c)
    (hc : ¬p∣c) (j : ℕ) [NeZero (p^(j+4))]
    (ψ : AddChar (ZMod (p^(j+4))) ℂ) (hψ : ψ.IsPrimitive) :
    ∑ x : ZMod (p^(j+4)), ψ (x^6) =
      ∑ x : ZMod (p^(j+4)), if p∣x.val then ψ (x^6) else 0 := by
  let h : ZMod (p^(j+4)) := ↑(p^(j+2) : ℕ)
  have hn : h^2 = 0 := by
    dsimp [h]
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact pow_dvd_pow p (by omega)
  apply sum_on_multiples ψ hψ h hn
  intro x
  have val : 6*h*x^5 = (((p^(j+3)*(c*x.val^5) : ℕ)) : ZMod (p^(j+4))) := by
    have hs : (6:ZMod (p^(j+4))) = (p:ZMod (p^(j+4)))*c := by
      simpa only [Nat.cast_ofNat, Nat.cast_mul] using congrArg (fun z : ℕ => (z:ZMod (p^(j+4)))) h6
    dsimp [h]
    push_cast
    rw [hs, ZMod.natCast_zmod_val, pow_succ (p:ZMod (p^(j+4))) (j+2)]
    ring
  rw [val, ZMod.natCast_eq_zero_iff]
  generalize x.val = v
  rw [show p^(j+4) = p^(j+3)*p by rw [pow_succ], Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _),
      hp.dvd_mul, or_iff_right hc]
  exact ⟨hp.dvd_of_dvd_pow, fun hd => dvd_pow hd (by decide : 5 ≠ 0)⟩

private theorem sum_multiples_as_range {p q m : ℕ} [NeZero q] (hp : 0 < p) (hq : q=p*m)
    (f : ZMod q → ℂ) :
    (∑ x : ZMod q, if p ∣ x.val then f x else 0) =
      ∑ y ∈ Finset.range m, f (↑(p*y)) := by
  classical
  rw [← Finset.sum_filter]
  have ht (y : ℕ) (hy : y ∈ Finset.range m) : p*y < q := by
    rw [hq]
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hy) hp
  have hv (x : ZMod q) (hx : x ∈ Finset.univ.filter (fun z : ZMod q => p ∣ z.val)) :
      ↑(p*(x.val/p)) = x := by
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2, ZMod.natCast_zmod_val]
  apply Finset.sum_nbij' (fun x : ZMod q => x.val/p) (fun y : ℕ => (↑(p*y) : ZMod q))
  · intro x hx
    apply Finset.mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [← hq, Nat.mul_comm m p] using x.val_lt)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt (ht y hy)]; exact dvd_mul_right p y⟩
  · exact hv
  · intro y hy
    rw [ZMod.val_natCast_of_lt (ht y hy), Nat.mul_div_cancel_left y hp]
  · intro x hx
    rw [hv x hx]
/-- Once the unit contribution cancels, levels at most six have a constant nonunit sum. -/
theorem sixth_small_level {p t : ℕ} (hp : 0<p) (ht : t+1≤6) [NeZero (p^(t+1))]
    (ψ : AddChar (ZMod (p^(t+1))) ℂ)
    (hs : ∑ x : ZMod (p^(t+1)), ψ (x^6) =
      ∑ x : ZMod (p^(t+1)), if p ∣ x.val then ψ (x^6) else 0) :
    ∑ x : ZMod (p^(t+1)), ψ (x^6) = (p^t : ℕ) := by
  rw [hs,sum_multiples_as_range hp (pow_succ' p t)]
  have h (y : ℕ) : (↑(p*y) : ZMod (p^(t+1)))^6=0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p ht) _
  simp_rw [h]
  simp

theorem sum_period_blocks {f : ℕ → ℂ} {d : ℕ} (hp : ∀ y, f (d+y) = f y) (k : ℕ) :
    ∑ y ∈ Finset.range (d*k), f y = k * ∑ y ∈ Finset.range d, f y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (d*k) d, Finset.sum_range_add]
    simp only [hp,ih,Nat.cast_succ]
    ring

/-- The large-level recurrence as an unnormalized sum. The lower-level character is
evaluated using its natural representatives. -/
theorem sixth_large_level {p : ℕ} (hp : 0<p) (j : ℕ) [NeZero (p^(j+6))]
    (ψ : AddChar (ZMod (p^(j+6))) ℂ)
    (hs : ∑ x : ZMod (p^(j+6)), ψ (x^6) =
      ∑ x : ZMod (p^(j+6)), if p ∣ x.val then ψ (x^6) else 0) :
    ∑ x : ZMod (p^(j+6)), ψ (x^6) =
       (p^5 : ℕ) * ∑ y ∈ Finset.range (p^j), ψ ((↑(p*y))^6) := by
  rw [hs,sum_multiples_as_range hp (pow_succ' p (j+5)),pow_add p j 5]
  apply sum_period_blocks
  intro y
  apply congrArg ψ
  rw [← Nat.cast_pow,← Nat.cast_pow,ZMod.natCast_eq_natCast_iff]
  have h : p^j+y ≡ y [MOD p^j] := by simp [Nat.ModEq]
  have hmm := (h.pow 6).mul_left' (p^6)
  simpa [mul_pow, pow_add, Nat.mul_comm] using hmm

end

section

private theorem local_nonunits {p t a : ℕ} (hp : p.Prime) (ht : 2≤t) (hex : p∣6 → 4≤t)
    [NeZero (p^t)] (hc : a.Coprime (p^t)) :
    let ψ := ZMod.stdAddChar.mulShift (a : ZMod (p^t))
    ∑ x, ψ (x^6) = ∑ x : ZMod (p^t), if p∣x.val then ψ (x^6) else 0 := by
  by_cases bad : p∣6
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (hex bad)
    have hj' : t=j+4 := by omega
    clear hj
    subst t
    rcases hp.dvd_mul.mp (show p∣2*3 from bad) with h | h
    · have eq := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
      subst p
      exact sixth_sum_exceptional (c:=3) Nat.prime_two (by decide) (by decide) j _ (shifted_primitive hc)
    · have eq := ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one
      subst p
      exact sixth_sum_exceptional (c:=2) Nat.prime_three (by decide) (by decide) j _ (shifted_primitive hc)
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht
    have hj' : t=j+2 := by omega
    clear hj
    subst t
    exact sixth_sum_prime_pow hp bad _ _ (shifted_primitive hc)

theorem sixthB_small_level {p t a : ℕ} (hp : p.Prime) (ht : 2≤t) (ht' : t≤6)
    (hex : p∣6 → 4≤t) (hc : a.Coprime (p^t)) : sixthB (p^t) a = (p:ℂ)⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 1≤t)
  have hj' : t=j+1 := by omega
  clear hj
  subst t
  have hs := sixth_small_level hp.pos ht'
      (ZMod.stdAddChar.mulShift (a:ZMod (p^(j+1)))) (local_nonunits hp ht hex hc)
  rw [sixthB_eq]
  simp only [AddChar.mulShift_apply] at hs
  rw [hs]
  push_cast
  rw [pow_succ]
  field_simp [show (p:ℂ)≠0 by exact_mod_cast hp.ne_zero]

theorem sixthB_raise {p a : ℕ} (hp : p.Prime) (j : ℕ) (hc : a.Coprime (p^(j+6))) :
    sixthB (p^(j+6)) a = (p:ℂ)⁻¹*sixthB (p^j) a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hs := sixth_large_level hp.pos j (ZMod.stdAddChar.mulShift (a:ZMod (p^(j+6))))
    (local_nonunits hp (by omega) (by omega) hc)
  simp only [AddChar.mulShift_apply] at hs
  rw [sixthB_eq,hs,sixthB]
  have hred (y : ℕ) : ZMod.stdAddChar ((a:ZMod (p^(j+6)))*(↑(p*y):ZMod (p^(j+6)))^6) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(a*y^6:ℕ)/↑(p^j:ℕ)) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
    congr 1
    push_cast
    rw [pow_add]
    field_simp [show (p:ℂ)≠0 by exact_mod_cast hp.ne_zero]
  simp_rw [hred]
  push_cast
  rw [pow_add]
  field_simp [show (p:ℂ)≠0 by exact_mod_cast hp.ne_zero]

theorem sixthB_prime {p a : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    ‖sixthB p a‖ ≤ 5*Real.sqrt p/p := by
  have : Fact p.Prime := ⟨hp⟩
  have he := sixth_gauss_bound (shifted_primitive hc)
  rw [sixthB_eq,norm_mul,norm_inv]
  simp only [AddChar.mulShift_apply,ZMod.card] at he
  rw [Complex.norm_natCast]
  simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Nat.cast_nonneg _))

end
theorem completeSixth_eq (q r : ℕ) : completeSixth q (r:ℤ) = sixthB q r := by
  unfold completeSixth cycleMean sixthB
  rw [div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp [phase6]
  congr 1; push_cast; ring

private theorem norm_le_one {q a : ℕ} (hq : 0<q) : ‖sixthB q a‖ ≤ 1 := by
  rw [← completeSixth_eq]
  exact completeSixth_norm _ _ hq

/-- Multiplicative losses for the sixth power of the normalized complete sum.
Every prime from 125 onward contributes a factor of one. -/
private def primeLoss (p : ℕ) : ℚ :=
  if p=2 ∨ p=3 then (p:ℚ)^3
  else if p<125 then max 1 (min (p:ℚ) (15625/(p:ℚ)^2)) else 1

private def smallPrimes := (Finset.range 125).filter Nat.Prime
private def totalLoss (n : ℕ) : ℚ :=
  ∏ p ∈ smallPrimes, if p∣n then primeLoss p else 1

private theorem primeLoss_one (p : ℕ) : 1 ≤ primeLoss p := by
  unfold primeLoss
  split_ifs with h
  · rcases h with rfl|rfl <;> norm_num
  · exact le_max_left _ _
  · rfl

private theorem totalLoss_bound (n : ℕ) : totalLoss n ≤ (8192:ℚ)^6 := by
  have certificate : ∏ p ∈ smallPrimes, primeLoss p ≤ (8192:ℚ)^6 := by decide +kernel
  apply le_trans _ certificate
  unfold totalLoss
  apply Finset.prod_le_prod
  · intro p _; split <;> linarith [primeLoss_one p]
  · intro p _; split <;> simp [primeLoss_one]

private theorem loss_power {p t : ℕ} (hp : p.Prime) (ht : 0<t) :
    totalLoss (p^t) = primeLoss p := by
  have unique (b : ℕ) (hb : b ∈ smallPrimes) (hbp : b≠p) : ¬b∣p^t := by
    intro h
    have prime := (Finset.mem_filter.mp hb).2
    exact hbp (((Nat.dvd_prime hp).mp (prime.dvd_of_dvd_pow h)).resolve_left prime.ne_one)
  have outside (hn : p ∉ smallPrimes) : primeLoss p=1 := by
    have hge : 125 ≤ p := by
      by_contra! h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hp⟩)
    simp [primeLoss, show ¬(p=2 ∨ p=3) by omega, Nat.not_lt.mpr hge]
  unfold totalLoss
  rw [Finset.prod_eq_single p]
  · exact if_pos (dvd_pow_self p ht.ne')
  · intro b hb hbp
    exact if_neg (unique b hb hbp)
  · intro hn; simp [outside hn]

private theorem loss_coprime {m n : ℕ} (hc : m.Coprime n) :
    totalLoss (m*n)=totalLoss m*totalLoss n := by
  unfold totalLoss
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p mem
  have hp := (Finset.mem_filter.mp mem).2
  have sep (h1 : p∣m) (h2 : p∣n) : False := by
    have h := Nat.dvd_gcd h1 h2
    rw [show Nat.gcd m n=1 from hc] at h
    exact hp.not_dvd_one h
  by_cases h1 : p∣m <;> by_cases h2 : p∣n <;> simp_all [hp.dvd_mul]

private theorem prime_level_loss {p a : ℕ} (hp : p.Prime) (hc : a.Coprime p) :
    (p:ℝ)*‖sixthB p a‖^6 ≤ (primeLoss p : ℝ) := by
  have pr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have trivial : (p:ℝ)*‖sixthB p a‖^6 ≤ p := by
    apply mul_le_of_le_one_right pr.le
    simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_one (a:=a) hp.pos) 6
  have gauss : (p:ℝ)*‖sixthB p a‖^6 ≤ 15625/(p:ℝ)^2 := calc
    _ ≤ (p:ℝ)*(5*Real.sqrt p/p)^6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (sixthB_prime hp hc) 6) pr.le
    _ = _ := by
      rw [div_pow, mul_pow, show (Real.sqrt p)^6=(p:ℝ)^3 by
        rw [show 6=2*3 by decide, pow_mul, Real.sq_sqrt pr.le]]
      field_simp
      norm_num
  by_cases bad : p=2 ∨ p=3
  · rcases bad with rfl|rfl <;> exact trivial.trans (by norm_num [primeLoss])
  by_cases small : p<125
  · simp only [primeLoss, if_neg bad, if_pos small, Rat.cast_max, Rat.cast_min,
      Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
    exact (le_min trivial gauss).trans (le_max_right _ _)
  · have hge : (125:ℝ) ≤ p := by exact_mod_cast (le_of_not_gt small)
    simp only [primeLoss, if_neg bad, if_neg small, Rat.cast_one]
    apply gauss.trans
    apply (div_le_one (by positivity)).mpr
    exact (show (15625:ℝ) = 125^2 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hge 2)

private theorem prime_power_loss {p : ℕ} (hp : p.Prime) (t : ℕ) (ht : 0<t) (a : ℕ)
    (hc : a.Coprime (p^t)) : (p^t : ℕ)*‖sixthB (p^t) a‖^6 ≤ (primeLoss p : ℝ) := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    have pr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have one : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
    by_cases first : t=1
    · subst t; simpa using prime_level_loss hp (by simpa using hc)
    by_cases small : t≤6
    · by_cases bad : p∣6 ∧ t≤3
      · obtain ⟨div,t3⟩ := bad
        have badp : p=2 ∨ p=3 := by
          rcases hp.dvd_mul.mp (show p∣2*3 from div) with h2|h3
          · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
          · exact Or.inr (((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one)
        simp only [primeLoss,if_pos badp,Rat.cast_pow,Rat.cast_natCast,Nat.cast_pow]
        apply (mul_le_of_le_one_right (pow_nonneg pr.le t)
            (show ‖sixthB (p^t) a‖^6 ≤ 1 by
              simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_one (a:=a) (pow_pos hp.pos t)) 6)).trans
        exact pow_le_pow_right₀ one t3
      have cancel := sixthB_small_level hp (by omega : 2≤t) small (by intro h; by_contra! h'; exact bad ⟨h,by omega⟩) hc
      rw [cancel, norm_inv, Complex.norm_natCast, Nat.cast_pow, inv_pow, ← div_eq_mul_inv]
      apply le_trans ((div_le_one (by positivity)).mpr (pow_le_pow_right₀ one small))
      exact_mod_cast primeLoss_one p
    have large : 6≤t := by omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le large
    have eq : t=j+6 := by omega
    have jp : 0<j := by omega
    rw [eq] at hc ⊢
    have prev := ih j (by omega) jp a (hc.coprime_dvd_right (pow_dvd_pow p (by omega : j≤j+6)))
    rw [sixthB_raise hp j hc, norm_mul, norm_inv, Complex.norm_natCast]
    convert prev using 1
    push_cast
    rw [pow_add, mul_pow, inv_pow]
    field_simp

/-- Uniform denominator decay of the normalized complete sixth-power sum.
The finite product of prime losses is certified by exact rational arithmetic. -/
theorem complete_envelope (q a : ℕ) (hq : 0<q) (hc : a.Coprime q) :
    (q:ℝ)*‖completeSixth q (a:ℤ)‖^6 ≤ (8192:ℝ)^6 := by
  rw [completeSixth_eq]
  have allQ : ∀ n b : ℕ, 2≤n → b.Coprime n → (n:ℝ)*‖sixthB n b‖^6 ≤ (totalLoss n:ℝ) := by
    apply Nat.recOnPosPrimePosCoprime
    · intro p t hp ht b _ h
      rw [loss_power hp ht]
      exact prime_power_loss hp t ht b h
    · intro _ h; omega
    · intro _ h; omega
    · intro m n hm hn cop hmB hnB b _ hb
      have : NeZero m := ⟨by omega⟩
      have : NeZero n := ⟨by omega⟩
      have A := hmB (b*n^5) hm ((hb.coprime_dvd_right (dvd_mul_right m n)).mul_left (cop.symm.pow_left 5))
      have B := hnB (b*m^5) hn ((hb.coprime_dvd_right (dvd_mul_left n m)).mul_left (cop.pow_left 5))
      rw [sixthB_mul cop, norm_mul, loss_coprime cop, Nat.cast_mul, Rat.cast_mul,
        mul_pow, mul_mul_mul_comm]
      apply mul_le_mul A B (by positivity)
      exact (by positivity : 0≤(m:ℝ)*‖sixthB m (b*n^5)‖^6).trans A
  by_cases trivial : q=1
  · subst q; norm_num [sixthB_one]
  exact (allQ q a (by omega) hc).trans (by exact_mod_cast totalLoss_bound q)

section ResidueCounts

open Finset

/-- Counts ordered s-tuples of residues whose sixth powers sum to z. -/
def residueCount {q : ℕ} [NeZero q] : ℕ → ZMod q → ℕ
  | 0, z => if z=0 then 1 else 0
  | s+1, z => ∑ x : ZMod q, residueCount s (z-x^6)

/-- The count normalized by the number of free coordinates. -/
noncomputable def localDensity (q : ℕ) [NeZero q] (m : ℤ) : ℝ :=
  (residueCount 19 (m:ZMod q):ℝ)/(q:ℝ)^18

private theorem count_crt {u v : ℕ} [NeZero u] [NeZero v] (h : u.Coprime v)
    (s : ℕ) (z : ZMod (u*v)) :
    residueCount s z = residueCount s ((ZMod.chineseRemainder h) z).1 *
      residueCount s ((ZMod.chineseRemainder h) z).2 := by
  let e := ZMod.chineseRemainder h
  change _ = residueCount s (e z).1 * residueCount s (e z).2
  induction s generalizing z with
  | zero =>
    by_cases hz : z=0
    · subst z; simp [residueCount]
    have nz : (e z).1≠0 ∨ (e z).2≠0 := by
      by_contra! hn
      exact hz (e.injective (by simpa only [map_zero] using Prod.ext hn.1 hn.2))
    rcases nz with hn | hn <;> simp [residueCount,hz,hn]
  | succ s ih =>
    simp only [residueCount]
    calc
      _ = ∑ x : ZMod u × ZMod v,
          residueCount s ((e z).1-x.1^6) * residueCount s ((e z).2-x.2^6) := by
        apply Fintype.sum_equiv e.toEquiv
        intro x
        have h := ih (z-x^6)
        rw [map_sub, map_pow] at h
        exact h
      _ = _ := by rw [Fintype.sum_prod_type, sum_mul]; simp_rw [mul_sum]

theorem localDensity_mul {u v : ℕ} [NeZero u] [NeZero v] (h : u.Coprime v) (m : ℤ) :
    localDensity (u*v) m = localDensity u m * localDensity v m := by
  unfold localDensity
  rw [count_crt h]
  simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast, Nat.cast_mul, mul_pow]
  ring

/-- The transform of an s-fold count is the sth power of the one-variable sum. -/
theorem residue_transform {q : ℕ} [NeZero q] {R : Type*} [CommSemiring R]
    (w : ZMod q → R) (zero : w 0=1) (add : ∀ x y, w (x+y)=w x*w y) (s : ℕ) :
    ∑ z : ZMod q, (residueCount s z:R)*w z = (∑ x : ZMod q, w (x^6))^s := by
  classical
  induction s with
  | zero =>
    simp [residueCount, zero, apply_ite, ite_mul]
  | succ s ih =>
    simp only [residueCount, Nat.cast_sum, sum_mul]
    rw [Finset.sum_comm, pow_succ, ← ih, Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    symm
    apply Fintype.sum_equiv (Equiv.addRight (x^6))
    intro y
    change (residueCount s y:R)*w y*w (x^6) =
      (residueCount s (y+x^6-x^6):R)*w (y+x^6)
    rw [add_sub_cancel_right,add,mul_assoc]

private theorem residue_mass {q : ℕ} [NeZero q] (s : ℕ) :
    ∑ z : ZMod q, residueCount s z = q^s := by
  simpa using residue_transform (fun _ : ZMod q => (1:ℕ)) rfl (by simp) s

private theorem finite_inversion {q : ℕ} [NeZero q] (s : ℕ) (m : ZMod q) :
    (∑ a : ZMod q, ZMod.stdAddChar (a*(-m))*
        (∑ x : ZMod q, ZMod.stdAddChar (a*x^6))^s) =
      (q:ℂ)*(residueCount s m:ℂ) := by
  classical
  let ψ := ZMod.stdAddChar (N:=q)
  change (∑ a : ZMod q, ψ (a*(-m)) * (∑ x : ZMod q, ψ (a*x^6))^s) = _
  have tr (a : ZMod q) := residue_transform (fun z : ZMod q => ψ (a*z))
    (by simp) (fun x y => by rw [mul_add, ψ.map_add_eq_mul]) s
  calc
    _ = ∑ a : ZMod q, ∑ z : ZMod q, (residueCount s z:ℂ)*ψ (a*(z-m)) := by
      apply sum_congr rfl
      intro a _
      rw [← tr a, mul_sum]
      apply sum_congr rfl
      intro z _
      rw [sub_eq_add_neg, mul_add, ψ.map_add_eq_mul]
      ring
    _ = ∑ z : ZMod q, (residueCount s z:ℂ)*(if z=m then q else 0) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro z _
      rw [← mul_sum]
      have ortho := AddChar.sum_mulShift (z-m) (ZMod.isPrimitive_stdAddChar q)
      simpa only [ψ, sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
        congrArg (fun c : ℂ => (residueCount s z:ℂ)*c) ortho
    _ = _ := by simp [mul_comm]

/-- A single rational center, including its Fourier phase at the target. -/
noncomputable def coefficientTerm (q a : ℕ) (m : ℤ) : ℂ :=
  fourier (-m) (((a:ℝ)/q:ℝ):SixthPowerCover.Pillai.Circle)*completeSixth q (a:ℤ)^19

noncomputable def primitiveCoefficient (q : ℕ) (m : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), coefficientTerm q a m

private theorem target_character {q : ℕ} [NeZero q] (a : ℕ) (m : ℤ) :
    fourier (-m) (((a:ℝ)/q:ℝ):SixthPowerCover.Pillai.Circle) =
      ZMod.stdAddChar ((a:ZMod q)*(-(m:ZMod q))) := by
  rw [show (a:ZMod q)*(-(m:ZMod q)) = (((a:ℤ)*(-m):ℤ):ZMod q) by push_cast; ring,
    ZMod.stdAddChar_apply,ZMod.toCircle_intCast,fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- All frequencies of denominator dividing q recover the normalized residue count. -/
theorem complete_spectrum (q : ℕ) [NeZero q] (m : ℤ) :
    (∑ a ∈ range q, coefficientTerm q a m) = (localDensity q m:ℂ) := by
  classical
  let ψ := ZMod.stdAddChar (N:=q)
  let F (a : ZMod q) := ψ (a*(-(m:ZMod q))) * (∑ x : ZMod q, ψ (a*x^6))^19
  calc
    _ = (q:ℂ)⁻¹^19 * ∑ a ∈ range q, F a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [coefficientTerm,target_character, completeSixth_eq,sixthB_eq,mul_pow]
      dsimp only [F,ψ]
      ring
    _ = (q:ℂ)⁻¹^19 * ((q:ℂ)*residueCount 19 (m:ZMod q)) := by
      rw [← zmod_sum_range F]
      exact congrArg ((q:ℂ)⁻¹^19 * ·) (finite_inversion 19 (m:ZMod q))
    _ = _ := by
      have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
      unfold localDensity
      push_cast
      field_simp


private def polynomialCode (b n : ℕ) (c : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, c i*b^i

private def packedResidues (q s : ℕ) : ℕ :=
  let b := q^s+2
  (∑ x ∈ range q, b^(x^6%q))^s % (b^q-1)

private def densityCheck (q top bot : ℕ) : Bool :=
  let b := q^19+2
  let v := packedResidues q 19
  (List.range q).all (fun i => decide (top*q^18 ≤ bot*(v/b^i%b)))

private theorem code_shift (b n : ℕ) (c : ℕ → ℕ) :
    polynomialCode b (n+1) c = c 0+b*polynomialCode b n (fun i => c (i+1)) := by
  unfold polynomialCode
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

private theorem code_digit (b : ℕ) (hb : 0<b) (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i<n, c i < b) (z : ℕ) (hz : z<n) :
    polynomialCode b n c / b^z % b = c z := by
  induction n generalizing c z with
  | zero => omega
  | succ n ih =>
    rw [code_shift]
    cases z with
    | zero => simp [Nat.mod_eq_of_lt (hc 0 (by omega))]
    | succ z =>
      rw [pow_succ' b, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
          Nat.div_eq_of_lt (hc 0 (by omega)), zero_add]
      exact ih (fun i => c (i+1)) (fun i hi => hc (i+1) (by omega)) z (by omega)

private theorem code_small {q : ℕ} [NeZero q] (s : ℕ) :
    let b := q^s+2
    polynomialCode b q (fun i => residueCount s (i:ZMod q)) < b^q-1 := by
  intro b
  have qp := NeZero.pos q
  have bb : 1 ≤ b := by dsimp [b]; omega
  have v := residue_mass (q:=q) s
  rw [zmod_sum_range] at v
  have bound : polynomialCode b q (fun i => residueCount s (i:ZMod q)) ≤ q^s*b^(q-1) := calc
    _ ≤ ∑ i ∈ range q, residueCount s (i:ZMod q)*b^(q-1) := by
      apply sum_le_sum
      intro i hi
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega))
    _ = _ := by rw [← sum_mul,v]
  have factor : b^(q-1+1) = b^(q-1)*b := pow_succ b _
  rw [Nat.sub_add_cancel qp] at factor
  rw [factor]
  have pos := Nat.one_le_pow (q-1) b (by omega)
  have total : polynomialCode b q (fun i => residueCount s (i:ZMod q))+2 ≤ b^(q-1)*b := calc
    _ ≤ q^s*b^(q-1)+2 := Nat.add_le_add_right bound 2
    _ ≤ q^s*b^(q-1)+2*b^(q-1) := by omega
    _ = _ := by dsimp only [b]; ring
  omega

private theorem packed_correct {q : ℕ} [NeZero q] (s : ℕ) :
    packedResidues q s = polynomialCode (q^s+2) q (fun i => residueCount s (i:ZMod q)) := by
  let b := q^s+2
  let d := b^q-1
  let v := polynomialCode b q (fun i => residueCount s (i:ZMod q))
  let β : ZMod d := (b:ZMod d)
  have bb : 1 ≤ b := by dsimp [b]; omega
  have root : β^q=1 := by
    have pos := pow_pos (show 0<b by omega) q
    have e : (b^q:ℕ)=d+1 := by dsimp [d]; omega
    have h := congrArg (fun i : ℕ => (i:ZMod d)) e
    simpa only [β,Nat.cast_pow,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add] using h
  have phase_mod (k : ℕ) : β^(k%q)=β^k := by
    calc
      _ = β^(k%q) * (β^q)^(k/q) := by rw [root,one_pow,mul_one]
      _ = _ := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  let w (z : ZMod q) := β^z.val
  have wz : w 0=1 := by simp [w]
  have wa (x y : ZMod q) : w (x+y)=w x*w y := by
    dsimp only [w]
    rw [ZMod.val_add, phase_mod, pow_add]
  have h := residue_transform w wz wa s
  have hphase : ∑ x : ZMod q, w (x^6) =
      (((∑ i ∈ range q, b^(i^6%q)) : ℕ):ZMod d) := by
    rw [zmod_sum_range, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [w,β]
    rw [←Nat.cast_pow i 6,ZMod.val_natCast,Nat.cast_pow]
  rw [hphase,zmod_sum_range] at h
  have eq : (v:ZMod d) = ↑((∑ i ∈ range q, b^(i^6%q))^s : ℕ) := by
    calc
      (v:ZMod d) = ∑ x ∈ range q, (residueCount s (x:ZMod q):ZMod d)*w (x:ZMod q) := by
        simp only [v,polynomialCode,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,w,ZMod.val_natCast,phase_mod,β]
      _ = _ := h.trans (Nat.cast_pow _ _).symm
  have hmod := (ZMod.natCast_eq_natCast_iff ..).mp eq
  change v%d = ((∑ i ∈ range q, b^(i^6%q))^s)%d at hmod
  rw [Nat.mod_eq_of_lt (show v<d from code_small (q:=q) s)] at hmod
  exact hmod.symm

private theorem packed_digit {q : ℕ} [NeZero q] (s : ℕ) (z : ZMod q) :
    packedResidues q s / (q^s+2)^z.val % (q^s+2) = residueCount s z := by
  have mass := residue_mass (q:=q) s
  have bound (i : ℕ) (_hi : i<q) : residueCount s (i:ZMod q) < q^s+2 := by
    have hh := single_le_sum (fun j _ => Nat.zero_le (residueCount s j))
                             (mem_univ (i:ZMod q))
    omega
  rw [packed_correct, code_digit _ (by omega) _ _ bound _ z.val_lt, ZMod.natCast_zmod_val]

private theorem densityCheck_sound {q top bot : ℕ} [NeZero q] (hb : 0<bot)
    (cert : densityCheck q top bot = true) (m : ℤ) : (top:ℝ)/bot ≤ localDensity q m := by
  let z := (m:ZMod q)
  have hh := (List.all_eq_true.mp cert) z.val (List.mem_range.mpr z.val_lt)
  change decide (top*q^18 ≤ bot*(packedResidues q 19 / (q^19+2)^z.val % (q^19+2))) = true at hh
  rw [packed_digit,decide_eq_true_eq] at hh
  unfold localDensity
  apply (div_le_div_iff₀ (by exact_mod_cast hb) (pow_pos (by exact_mod_cast NeZero.pos q) 18)).mpr
  rw [mul_comm (residueCount 19 (m:ZMod q):ℝ)]
  exact_mod_cast hh

private def calibratedRatio (q : ℕ) : ℕ × ℕ :=
  if q=2 ∨ q=4 ∨ q=8 then (9,16)
  else if q=3 ∨ q=9 ∨ q=27 then (3,10)
  else if q=7 then (21,100)
  else if q=13 then (3,4)
  else (19,20)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem calibrated_checks :
    (List.range 125).all (fun q =>
      if q.Prime ∨ q=4 ∨ q=8 ∨ q=9 ∨ q=27 then
        densityCheck q (calibratedRatio q).1 (calibratedRatio q).2 else true) = true := by
  decide +kernel

theorem small_local_density {q : ℕ} [NeZero q] (hq : q < 125)
    (classQ : q.Prime ∨ q=4 ∨ q=8 ∨ q=9 ∨ q=27) (m : ℤ) :
    ((calibratedRatio q).1:ℝ)/(calibratedRatio q).2 ≤ localDensity q m := by
  apply densityCheck_sound
  · unfold calibratedRatio; split_ifs <;> decide
  · have h := List.all_eq_true.mp calibrated_checks q (List.mem_range.mpr hq)
    simpa only [if_pos classQ] using h

private theorem cycleMean_repeat (q d : ℕ) (hq : 0<q) (hd : 0<d) (v : ℕ → ℂ)
    (hp : Function.Periodic v q) : cycleMean (d*q) v = cycleMean q v := by
  have hsum := sum_period_blocks (f:=v) (d:=q) (fun y => by rw [Nat.add_comm,hp y]) d
  unfold cycleMean
  rw [Nat.mul_comm d q, hsum, Nat.cast_mul]
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

private theorem coefficientTerm_scale {d q : ℕ} (hd : 0<d) (hq : 0<q) (a : ℕ) (m : ℤ) :
    coefficientTerm (d*q) (d*a) m = coefficientTerm q a m := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have freq : ((d:ℝ)*a)/((d:ℝ)*q) = (a:ℝ)/q := by field_simp
  have per : Function.Periodic (fun i : ℕ => phase6 ((a:ℝ)/q) i) q := by
    simpa only [Int.cast_natCast] using rational_period (a:ℤ) q hq
  unfold coefficientTerm completeSixth
  push_cast
  rw [freq, cycleMean_repeat q d hq hd _ per]

private theorem primitive_fiber {n d : ℕ} (hn : 0<n) (hdvd : d∣n) (m : ℤ) :
    (∑ b ∈ (range n).filter (fun b => n.gcd b=d), coefficientTerm n b m) =
      primitiveCoefficient (n/d) m := by
  obtain ⟨q,rfl⟩ := hdvd
  have hd := Nat.pos_of_mul_pos_right hn
  have hq := Nat.pos_of_mul_pos_left hn
  rw [Nat.mul_div_cancel_left q hd, primitiveCoefficient]
  symm
  apply Finset.sum_bij (fun a _ => d*a)
  · intro a ha
    obtain ⟨hlt,cop⟩ := mem_filter.mp ha
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hlt) hd),
      by rw [Nat.gcd_mul_left, cop.symm.gcd_eq_one, Nat.mul_one]⟩
  · intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_left hd eq
  · intro b hb
    obtain ⟨hlt,heq⟩ := mem_filter.mp hb
    have dvd : d∣b := heq ▸ Nat.gcd_dvd_right (d*q) b
    obtain ⟨a,rfl⟩ := dvd
    rw [Nat.gcd_mul_left] at heq
    have co : q.gcd a = 1 := Nat.eq_of_mul_eq_mul_left hd (heq.trans (Nat.mul_one d).symm)
    refine ⟨a,mem_filter.mpr ⟨mem_range.mpr ?_, (show q.Coprime a from co).symm⟩,rfl⟩
    exact (Nat.mul_lt_mul_left hd).mp (mem_range.mp hlt)
  · intro a _
    exact (coefficientTerm_scale hd hq a m).symm

/-- Grouping all frequencies by their reduced denominator gives the usual
divisor expansion for the normalized local count. -/
theorem divisor_spectrum (q : ℕ) [NeZero q] (m : ℤ) :
    (∑ d ∈ q.divisors, primitiveCoefficient d m) = (localDensity q m:ℂ) := by
  rw [← complete_spectrum, ← Nat.sum_div_divisors q (fun d => primitiveCoefficient d m)]
  calc
    _ = ∑ d ∈ q.divisors, ∑ b ∈ (range q).filter (fun b => q.gcd b=d), coefficientTerm q b m :=
      sum_congr rfl (fun d hd => (primitive_fiber (NeZero.pos q) (Nat.dvd_of_mem_divisors hd) m).symm)
    _ = _ := sum_fiberwise_of_maps_to (fun b _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q b,NeZero.ne q⟩) _

theorem prime_spectrum {p : ℕ} [NeZero p] (hp : p.Prime) (t : ℕ) (m : ℤ) :
    (∑ j ∈ range (t+1), primitiveCoefficient (p^j) m) = (localDensity (p^t) m:ℂ) := by
  rw [← divisor_spectrum (p^t) m,Nat.divisors_prime_pow hp,Finset.sum_map]
  rfl

private theorem primitive_one (m : ℤ) : primitiveCoefficient 1 m = 1 := by
  simp [primitiveCoefficient,coefficientTerm,completeSixth_eq,sixthB_one]

private theorem primitive_norm_moment (q : ℕ) (m : ℤ) (U : ℝ) (hU : 0≤U)
    (h : ∀ a<q, a.Coprime q → ‖sixthB q a‖^19≤U) :
    ‖primitiveCoefficient q m‖ ≤ q*U := by
  let S := (range q).filter (fun a => a.Coprime q)
  have card : S.card ≤ q := (card_filter_le ..).trans_eq (card_range q)
  calc
    _ ≤ ∑ a ∈ S, ‖coefficientTerm q a m‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ S, U := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ha,cp⟩ := mem_filter.mp ha
      have phase : ‖fourier (-m) (((a:ℝ)/q:ℝ):SixthPowerCover.Pillai.Circle)‖=1 :=
        _root_.Circle.norm_coe _
      rw [coefficientTerm,norm_mul,phase,one_mul,norm_pow,completeSixth_eq]
      exact h a (mem_range.mp ha) cp
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) hU


private theorem primitive_norm (q : ℕ) (m : ℤ) (U : ℝ) (hU : 0≤U)
    (h : ∀ a<q, a.Coprime q → ‖sixthB q a‖≤U) :
    ‖primitiveCoefficient q m‖ ≤ q*U^19 := by
  exact primitive_norm_moment q m (U^19) (pow_nonneg hU _) (fun a ha cop =>
    pow_le_pow_left₀ (norm_nonneg _) (h a ha cop) _)

private theorem first_levels_bound {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 2≤j) (j6 : j≤6)
    (hex : p∣6 → 4≤j) (m : ℤ) : ‖primitiveCoefficient (p^j) m‖ ≤ (p:ℝ)⁻¹^7 := by
  have pr : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have one : 1≤(p:ℝ) := by exact_mod_cast hp.pos
  have h := primitive_norm (p^j) m (p:ℝ)⁻¹ (by positivity) (fun a _ hc => by
    rw [sixthB_small_level hp hj j6 hex hc, norm_inv,Complex.norm_natCast])
  rw [Nat.cast_pow] at h
  calc
    _ ≤ _ := h
    _ ≤ (p:ℝ)^12*((p:ℝ)⁻¹)^19 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one (by omega)) (by positivity)
    _ = _ := by field_simp

private theorem high_level_norm {p : ℕ} (hp : p.Prime) (r k a : ℕ)
    (hc : a.Coprime (p^(r+6*k))) :
    ‖sixthB (p^(r+6*k)) a‖ ≤ ((p:ℝ)⁻¹)^k := by
  induction k with
  | zero =>
    rw [pow_zero, ← completeSixth_eq]
    exact completeSixth_norm _ _ (pow_pos hp.pos _)
  | succ k ih =>
    rw [show r+6*(k+1)=(r+6*k)+6 by omega] at hc ⊢
    rw [sixthB_raise hp _ hc,norm_mul,norm_inv,Complex.norm_natCast,pow_succ']
    exact mul_le_mul_of_nonneg_left
      (ih (hc.coprime_dvd_right (pow_dvd_pow p (by omega)))) (by positivity)

private theorem block_term_bound {p : ℕ} (hp : p.Prime) (r k : ℕ) (hr : r≤6) (m : ℤ) :
    ‖primitiveCoefficient (p^(r+6*k)) m‖ ≤ (p:ℝ)^6*(((p:ℝ)⁻¹)^13)^k := by
  have pr : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have one : 1≤(p:ℝ) := by exact_mod_cast hp.pos
  have h := primitive_norm (p^(r+6*k)) m ((p:ℝ)⁻¹^k) (by positivity)
    (fun a _ hc => high_level_norm hp r k a hc)
  have scale : ((p^(r+6*k):ℕ):ℝ) = (p:ℝ)^r*((p:ℝ)^6)^k := by rw [Nat.cast_pow,pow_add,pow_mul]
  rw [scale] at h
  have expEq : (((p:ℝ)⁻¹)^k)^19 = (((p:ℝ)⁻¹)^19)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm k 19]
  rw [expEq] at h
  calc
    _ ≤ _ := h
    _ = (p:ℝ)^r*(p^6*((p:ℝ)⁻¹)^19)^k := by rw [mul_pow]; ring
    _ = (p:ℝ)^r*(((p:ℝ)⁻¹)^13)^k := by
      rw [show (p:ℝ)^6*((p:ℝ)⁻¹)^19=((p:ℝ)⁻¹)^13 by field_simp]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one hr) (by positivity)

private theorem finite_geometric {z : ℝ} (hz : 0≤z) (hsmall : z≤1/2) (k : ℕ) :
    ∑ j ∈ range k, z^(j+1) ≤ 2*z := by
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    rw [sum_range_succ', show (∑ x ∈ range k, z^(x+1+1))=(∑ x ∈ range k, z^(x+1))*z by
      rw [sum_mul]; apply sum_congr rfl; intro x _; rw [pow_succ]]
    simp only [zero_add,pow_one]
    nlinarith [mul_le_mul_of_nonneg_right ih hz, mul_nonneg hz (show 0≤1-2*z by linarith)]

private theorem high_blocks {p : ℕ} (hp : p.Prime) (k : ℕ) (m : ℤ) :
    ∑ j ∈ range (6*k), ‖primitiveCoefficient (p^(j+7)) m‖ ≤ 12*((p:ℝ)⁻¹)^7 := by
  let z := ((p:ℝ)⁻¹)^13
  have pr : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have small : z≤1/2 := by
    have one : (p:ℝ)⁻¹ ≤ 1/2 := by
      rw [←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)
    apply le_trans _ one
    dsimp only [z]
    rw [show 13=12+1 by decide, pow_succ]
    exact mul_le_of_le_one_left (inv_nonneg.mpr pr.le)
      (pow_le_one₀ (inv_nonneg.mpr pr.le) (by linarith))
  have blocks (i : ℕ) :
      ∑ j ∈ range (6*i), ‖primitiveCoefficient (p^(j+7)) m‖ ≤
        6*(p:ℝ)^6*∑ b ∈ range i, z^(b+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,sum_range_add,sum_range_succ (fun b : ℕ => z^(b+1)) i,mul_add]
      apply add_le_add ih
      calc
        _ ≤ ∑ _j ∈ range 6, (p:ℝ)^6*z^(i+1) := by
          apply sum_le_sum
          intro j hj
          rw [show 6*i+j+7=(j+1)+6*(i+1) by omega]
          exact block_term_bound hp (j+1) (i+1) (by have := mem_range.mp hj; omega) m
        _ = _ := by simp; ring
  calc
    _ ≤ _ := blocks k
    _ ≤ 6*(p:ℝ)^6*(2*z) := mul_le_mul_of_nonneg_left
      (finite_geometric (by dsimp [z]; positivity) small _) (by positivity)
    _ = _ := by dsimp [z]; field_simp; norm_num

/-- From the first few prime-power levels, the total possible drop at all
subsequent levels is bounded uniformly. -/
theorem prime_density_stability {p : ℕ} [NeZero p] (hp : p.Prime) (g t : ℕ)
    (g1 : 1≤g) (g6 : g≤6) (bad : p∣6 → 3≤g) (gt : g≤t) (m : ℤ) :
    localDensity (p^g) m - 18*((p:ℝ)⁻¹)^7 ≤ localDensity (p^t) m := by
  let A (j : ℕ) := primitiveCoefficient (p^j) m
  have pr : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have low : ∑ j ∈ Ico (g+1) 7, ‖A j‖ ≤ 6*((p:ℝ)⁻¹)^7 := calc
    _ ≤ ∑ _j ∈ Ico (g+1) 7, ((p:ℝ)⁻¹)^7 := by
      apply sum_le_sum
      intro j hj
      have h := mem_Ico.mp hj
      exact first_levels_bound hp (by omega) (by omega) (fun hd => by have := bad hd; omega) m
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 7-(g+1)≤6 by omega)) (by positivity)
  have high : ∑ j ∈ Ico 7 (7+6*t), ‖A j‖ ≤ 12*((p:ℝ)⁻¹)^7 := by
    rw [sum_Ico_eq_sum_range,show 7+6*t-7=6*t by omega]
    simpa only [Nat.add_comm 7, A] using high_blocks hp t m
  have total : ∑ j ∈ Ico (g+1) (t+1), ‖A j‖ ≤ 18*((p:ℝ)⁻¹)^7 := calc
    _ ≤ ∑ j ∈ Ico (g+1) (7+6*t), ‖A j‖ := sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico le_rfl (by omega)) (fun _ _ _ => norm_nonneg _)
    _ = _ := (sum_Ico_consecutive (fun j => ‖A j‖) (by omega : g+1≤7) (by omega : 7≤7+6*t)).symm
    _ ≤ _ := (add_le_add low high).trans (by ring_nf; rfl)
  have eq : (localDensity (p^t) m:ℂ)-(localDensity (p^g) m:ℂ) = ∑ j ∈ Ico (g+1) (t+1), A j := by
    rw [sum_Ico_eq_sub _ (by omega : g+1≤t+1), ←prime_spectrum hp t, ←prime_spectrum hp g]
  have n := (norm_sum_le _ _).trans total
  rw [← eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at n
  linarith [(abs_le.mp n).1]

private def firstLevel (p : ℕ) : ℕ := if p=2 ∨ p=3 then 3 else 1

private def smallFactor (p : ℕ) : ℚ :=
  if p=2 then 1/3 else if p=3 then 1/4 else if p=7 then 1/5 else
  if p=13 then 1/2 else if p<125 then 9/10 else 1

private theorem smallFactor_bounds (p : ℕ) : 0 ≤ smallFactor p ∧ smallFactor p≤1 := by
  unfold smallFactor; split_ifs <;> norm_num

private theorem firstLevel_bounds (p : ℕ) : 1≤firstLevel p ∧ firstLevel p≤3 := by
  unfold firstLevel; split_ifs <;> decide

private theorem firstLevel_bad {p : ℕ} (hp : p.Prime) (d : p∣6) : 3≤firstLevel p := by
  rcases hp.dvd_mul.mp (show p∣2*3 from d) with h | h
  · have := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
    simp [firstLevel,this]
  · have := ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one
    simp [firstLevel,this]

private theorem calibrations_apply {p j : ℕ} (hp : p.Prime) (small : p<125)
    (jp : 0<j) (limit : j≤firstLevel p) :
    p^j<125 ∧ ((p^j).Prime ∨ p^j=4 ∨ p^j=8 ∨ p^j=9 ∨ p^j=27) ∧
    smallFactor p + 18*((p:ℚ)⁻¹)^7 ≤
      ((calibratedRatio (p^j)).1:ℚ)/(calibratedRatio (p^j)).2 := by
  have finite : ∀ a : Fin 125, a.val.Prime → ∀ i : Fin 4,
      0 < i.val → i.val≤firstLevel a.val →
      a.val^i.val<125 ∧
      ((a.val^i.val).Prime ∨ a.val^i.val=4 ∨ a.val^i.val=8 ∨ a.val^i.val=9 ∨ a.val^i.val=27) ∧
      smallFactor a.val+18*((a.val:ℚ)⁻¹)^7 ≤
        ((calibratedRatio (a.val^i.val)).1:ℚ)/(calibratedRatio (a.val^i.val)).2 := by decide +kernel
  have j4 : j<4 := by have := (firstLevel_bounds p).2; omega
  exact finite ⟨p,small⟩ hp ⟨j,j4⟩ jp limit

private theorem small_prime_power {p : ℕ} [NeZero p] (hp : p.Prime) (small : p<125)
    (t : ℕ) (ht : 0<t) (m : ℤ) : (smallFactor p:ℝ) ≤ localDensity (p^t) m := by
  let g := firstLevel p
  obtain ⟨g1,g3⟩ := firstLevel_bounds p
  have base (j : ℕ) (hj : 0<j) (hg : j≤g) :
      (smallFactor p:ℝ)+18*((p:ℝ)⁻¹)^7 ≤ localDensity (p^j) m := by
    obtain ⟨size,kind,margin⟩ := calibrations_apply hp small hj hg
    have lifted : ((smallFactor p+18*((p:ℚ)⁻¹)^7:ℚ):ℝ) ≤
        (((((calibratedRatio (p^j)).1:ℚ)/(calibratedRatio (p^j)).2):ℚ):ℝ) := Rat.cast_le.mpr margin
    push_cast at lifted
    exact lifted.trans (small_local_density size kind m)
  by_cases short : t≤g
  · linarith [base t ht short, show 0≤((p:ℝ)⁻¹)^7 by positivity]
  have stable := prime_density_stability hp g t g1 (by dsimp [g]; omega)
    (firstLevel_bad hp) (by omega) m
  linarith [base g g1 le_rfl]

/-- At every large prime the complete prime-power local density differs below
from one by at most the reciprocal square of the prime. -/
theorem large_prime_power_density {p : ℕ} [NeZero p] (hp : p.Prime) (large : 125≤p)
    (t : ℕ) (ht : 0<t) (m : ℤ) : 1-1/(p:ℝ)^2 ≤ localDensity (p^t) m := by
  have pr : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have big : (125:ℝ)≤p := by exact_mod_cast large
  let s := Real.sqrt (p:ℝ)
  have sq : s^2=(p:ℝ) := Real.sq_sqrt pr.le
  have sr : 0<s := Real.sqrt_pos.mpr pr
  have elev : 11 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have first : ‖primitiveCoefficient p m‖ ≤ (3/4)/(p:ℝ)^2 := by
    apply (primitive_norm p m (5*s/p) (by positivity) (fun _ _ h => sixthB_prime hp h)).trans
    apply (le_div_iff₀ (pow_pos pr 2)).mpr
    have id : (p:ℝ)*(5*s/p)^19*(p:ℝ)^2 = (5:ℝ)^19/s^13 := by
      rw [←sq]
      field_simp
    rw [id]
    apply (div_le_iff₀ (pow_pos sr _)).mpr
    exact (show (5:ℝ)^19≤(3/4)*11^13 by norm_num).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) elev _) (by norm_num))
  have tail : 18*((p:ℝ)⁻¹)^7 ≤ (1/4)/(p:ℝ)^2 := by
    apply (le_div_iff₀ (pow_pos pr _)).mpr
    rw [show 18*((p:ℝ)⁻¹)^7*(p:ℝ)^2 = 18/(p:ℝ)^5 by field_simp]
    apply (div_le_iff₀ (pow_pos pr _)).mpr
    exact (show (18:ℝ)≤(1/4)*125^5 by norm_num).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) big _) (by norm_num))
  have hx := prime_spectrum hp 1 m
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, primitive_one] at hx
  have hre := congrArg Complex.re hx
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re] at hre
  have rneg := (neg_le_abs (primitiveCoefficient p m).re).trans
    ((Complex.abs_re_le_norm _).trans first)
  have nd : ¬p∣6 := fun h => by have := Nat.le_of_dvd (by decide : 0<6) h; omega
  have stable := prime_density_stability hp 1 t (by decide) (by decide)
    (fun e => (nd e).elim) ht m
  simp only [pow_one] at stable
  have coeff : (3/4)/(p:ℝ)^2+(1/4)/(p:ℝ)^2=1/(p:ℝ)^2 := by ring
  linarith

private noncomputable def factorLower (p : ℕ) : ℝ :=
  (smallFactor p:ℝ)*(1-1/(p:ℝ)^2)

private theorem reciprocal_factor {p : ℕ} (hp : 1≤p) :
    0 ≤ 1-1/(p:ℝ)^2 ∧ 1-1/(p:ℝ)^2 ≤ 1 := by
  have one : (1:ℝ)≤p := by exact_mod_cast hp
  have h := one_le_pow₀ (n:=2) one
  constructor
  · exact sub_nonneg.mpr (by rw [one_div]; exact inv_le_one_of_one_le₀ h)
  · linarith [show 0≤1/(p:ℝ)^2 by positivity]

private theorem factorLower_nonneg {p : ℕ} (hp : p.Prime) : 0≤factorLower p :=
  mul_nonneg (by exact_mod_cast (smallFactor_bounds p).1) (reciprocal_factor hp.pos).1

private theorem local_factor {p : ℕ} [NeZero p] (hp : p.Prime) (j : ℕ) (hj : 0<j) (m : ℤ) :
    factorLower p ≤ localDensity (p^j) m := by
  by_cases low : p<125
  · exact (mul_le_of_le_one_right (by exact_mod_cast (smallFactor_bounds p).1)
      (reciprocal_factor hp.pos).2).trans (small_prime_power hp low j hj m)
  have one : smallFactor p = 1 := by
    simp [smallFactor, low, show p≠2 by omega, show p≠3 by omega,
      show p≠7 by omega, show p≠13 by omega]
  simpa only [factorLower,one,Rat.cast_one,one_mul] using
    large_prime_power_density hp (by omega) j hj m

private theorem factorization_lower (q : ℕ) [NeZero q] (m : ℤ) :
    ∏ p ∈ q.primeFactors, factorLower p ≤ localDensity q m := by
  suffices allQ : ∀ n : ℕ, ∀ [NeZero n], ∏ p ∈ n.primeFactors, factorLower p ≤ localDensity n m
    from allQ q
  apply Nat.recOnPosPrimePosCoprime
  · intro p j hp hj inst
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [Nat.primeFactors_prime_pow hj.ne' hp,prod_singleton]
    exact local_factor hp j hj m
  · intro hz
    exact (hz.out rfl).elim
  · intro _
    have h := divisor_spectrum 1 m
    simp only [Nat.divisors_one, sum_singleton,primitive_one] at h
    have r := congrArg Complex.re h
    simpa using r.le
  · intro u v hu hv hc hU hV inst
    have : NeZero u := ⟨by omega⟩
    have : NeZero v := ⟨by omega⟩
    rw [hc.primeFactors_mul,prod_union hc.disjoint_primeFactors,localDensity_mul hc]
    apply mul_le_mul hU hV (prod_nonneg (fun p h => factorLower_nonneg (Nat.prime_of_mem_primeFactors h)))
    unfold localDensity
    positivity

private theorem euler_telescope (k : ℕ) :
    ∏ j ∈ range k, (1-1/((j:ℝ)+2)^2) = ((k:ℝ)+2)/(2*((k:ℝ)+1)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [prod_range_succ,ih]
    push_cast
    field_simp
    ring

private theorem euler_lower (q : ℕ) :
    (1/2:ℝ) ≤ ∏ p ∈ q.primeFactors, (1-1/(p:ℝ)^2) := by
  let T := Ico 2 (2+q)
  have sub : q.primeFactors ⊆ T := by
    intro p hp
    have h1 := (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 := Nat.le_of_mem_primeFactors hp
    exact mem_Ico.mpr ⟨h1,by omega⟩
  have lower : (1/2:ℝ) ≤ ∏ p ∈ T, (1-1/(p:ℝ)^2) := by
    dsimp only [T]
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    simp only [Nat.cast_add,Nat.cast_ofNat,add_comm (2:ℝ), euler_telescope]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  exact lower.trans (prod_le_prod_of_subset_of_le_one sub
    (fun p hp => (reciprocal_factor (by have := (mem_Ico.mp hp).1; omega)).1)
    (fun p hp _ => (reciprocal_factor (by have := (mem_Ico.mp hp).1; omega)).2))

private theorem finite_factor_lower (q : ℕ) :
    (1/2048:ℝ) ≤ ∏ p ∈ q.primeFactors, (smallFactor p:ℝ) := by
  let primes := (range 125).filter Nat.Prime
  have cert : (1/2048:ℚ) ≤ ∏ p ∈ primes, smallFactor p := by decide +kernel
  have lifted : ((1/2048:ℚ):ℝ) ≤ ((∏ p ∈ primes, smallFactor p:ℚ):ℝ) := Rat.cast_le.mpr cert
  push_cast at lifted
  have realcert : (1/2048:ℝ) ≤ ∏ p ∈ primes, (smallFactor p:ℝ) := lifted
  let S := q.primeFactors.filter (fun p => p<125)
  have sub : S ⊆ primes := by
    intro p hp
    obtain ⟨mem,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr hp,Nat.prime_of_mem_primeFactors mem⟩
  apply (realcert.trans (prod_le_prod_of_subset_of_le_one sub
      (fun p _ => by exact_mod_cast (smallFactor_bounds p).1)
      (fun p _ _ => by exact_mod_cast (smallFactor_bounds p).2))).trans_eq
  apply prod_subset (filter_subset ..)
  intro p hp outside
  have big : 125≤p := by
    by_contra! low
    exact outside (mem_filter.mpr ⟨hp,low⟩)
  simp [smallFactor,show p≠2 by omega,show p≠3 by omega,show p≠7 by omega,
    show p≠13 by omega, Nat.not_lt.mpr big]

/-- Every residue class modulo every positive integer has normalized density
at least 1/4096 for sums of 19 sixth powers. -/
theorem uniform_local_density (q : ℕ) [NeZero q] (m : ℤ) : (1/4096:ℝ) ≤ localDensity q m := by
  apply le_trans _ (factorization_lower q m)
  simp only [factorLower,prod_mul_distrib]
  calc
    (1/4096:ℝ) = (1/2048)*(1/2) := by norm_num
    _ ≤ _ := mul_le_mul (finite_factor_lower q) (euler_lower q) (by norm_num)
      ((by norm_num : (0:ℝ)≤1/2048).trans (finite_factor_lower q))

private theorem primitive_large_decay {q : ℕ} (large : 2^240≤q) (m : ℤ) :
    ‖primitiveCoefficient q m‖ ≤ (2:ℝ)^207/(q:ℝ)^2 := by
  have qp : 0<q := (pow_pos (by decide : 0<2) 240).trans_le large
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have big : (2:ℝ)^240≤q := by exact_mod_cast large
  have bound (a : ℕ) (_ha : a<q) (cop : a.Coprime q) :
      ‖sixthB q a‖^19 ≤ (2:ℝ)^207/(q:ℝ)^3 := by
    let F := ‖sixthB q a‖
    have fpos : 0≤F := norm_nonneg _
    have h6 := complete_envelope q a qp cop
    rw [completeSixth_eq] at h6
    change (q:ℝ)*F^6 ≤ (8192:ℝ)^6 at h6
    have unit : (2:ℝ)^40 * F ≤ 8192 := by
      apply (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) fpos) (by norm_num) (by decide : 6≠0)).mp
      rw [mul_pow,←pow_mul]
      exact (mul_le_mul_of_nonneg_right big (pow_nonneg fpos _)).trans h6
    have cube := pow_le_pow_left₀ (mul_nonneg qr.le (pow_nonneg fpos _)) h6 3
    have scaled : (F^19*(q:ℝ)^3)*(2:ℝ)^40 ≤ (2:ℝ)^207*2^40 := calc
      _ = ((q:ℝ)*F^6)^3*(2^40*F) := by ring
      _ ≤ _ := mul_le_mul cube unit (mul_nonneg (by positivity) fpos) (by positivity)
      _ = _ := by norm_num
    exact (le_div_iff₀ (pow_pos qr 3)).mpr ((mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<2^40)).mp scaled)
  apply (primitive_norm_moment q m ((2:ℝ)^207/q^3) (by positivity) bound).trans_eq
  field_simp

private theorem reciprocal_tail {Q : ℕ} (hQ : 0<Q) (n : ℕ) :
    ∑ i ∈ range n, (1:ℝ)/((Q:ℝ)+i+1)^2 ≤ 1/(Q:ℝ)-1/((Q:ℝ)+n) := by
  have qr : 0<(Q:ℝ) := by exact_mod_cast hQ
  induction n with
  | zero => simp
  | succ n ih =>
    let x := (Q:ℝ)+n
    have pos : 0<x := by dsimp [x]; positivity
    have step : (1:ℝ)/(x+1)^2 ≤ 1/x-1/(x+1) := by
      field_simp
      nlinarith
    rw [sum_range_succ]
    push_cast
    change _+1/(x+1)^2 ≤ 1/(Q:ℝ)-1/((Q:ℝ)+(n+1))
    change _ ≤ 1/(Q:ℝ)-1/x at ih
    rw [show (Q:ℝ)+(n+1)=x+1 by dsimp only [x]; ring]
    linarith

/-- A finite collection of omitted reduced denominators has a small total
Fourier contribution once all denominators through 2^240 have been used. -/
theorem omitted_denominators {Q M : ℕ} (large : 2^240≤Q) (S : Finset ℕ) (m : ℤ)
    (hS : ∀ q∈S, Q<q ∧ q≤M) :
    ‖∑ q ∈ S, primitiveCoefficient q m‖ ≤ 1/(2:ℝ)^33 := by
  have qp : 0<Q := (pow_pos (by decide : 0<2) 240).trans_le large
  have pr : 0<(Q:ℝ) := by exact_mod_cast qp
  let T := Ico (Q+1) (Q+1+M)
  have sub : S ⊆ T := fun q hq => mem_Ico.mpr (by have := hS q hq; omega)
  have mass : ∑ q ∈ T, (1:ℝ)/(q:ℝ)^2 ≤ 1/(Q:ℝ) := by
    dsimp only [T]
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h := reciprocal_tail qp M
    simp only [Nat.cast_add,Nat.cast_one]
    simp_rw [show ∀ i : ℕ, (Q:ℝ)+1+i=(Q:ℝ)+i+1 by intro i; ring]
    exact h.trans (sub_le_self _ (by positivity))
  calc
    _ ≤ ∑ q ∈ S, ‖primitiveCoefficient q m‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ S, (2:ℝ)^207*(1/(q:ℝ)^2) := by
      apply sum_le_sum
      intro q hq
      simpa only [mul_one_div] using primitive_large_decay (large.trans (hS q hq).1.le) m
    _ ≤ ∑ q ∈ T, (2:ℝ)^207*(1/(q:ℝ)^2) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ (2:ℝ)^207*(1/(Q:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left mass (by positivity)
    _ ≤ (2:ℝ)^207*(1/(2:ℝ)^240) := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast large)) (by positivity)
    _ = _ := by norm_num

/-- The finite singular series used by the central arcs is uniformly
positive at every integer target. -/
theorem truncated_singular_lower {Q : ℕ} (large : 2^240≤Q) (m : ℤ) :
    (1/8192:ℝ) ≤ (∑ q ∈ Icc 1 Q, primitiveCoefficient q m).re := by
  let M := Q.factorial
  have mp : 0<M := Nat.factorial_pos _
  have : NeZero M := ⟨mp.ne'⟩
  let S := Icc 1 Q
  let D := M.divisors \ S
  have sub : S ⊆ M.divisors := by
    intro q h
    obtain ⟨hpos,hQ⟩ := mem_Icc.mp h
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hpos hQ,mp.ne'⟩
  have hi (q : ℕ) (hq : q∈D) : Q<q ∧ q≤M := by
    obtain ⟨div,out⟩ := mem_sdiff.mp hq
    have hqpos := Nat.pos_of_mem_divisors div
    exact ⟨by by_contra! bad; exact out (mem_Icc.mpr ⟨hqpos,bad⟩),
      Nat.le_of_dvd mp (Nat.dvd_of_mem_divisors div)⟩
  have err := omitted_denominators large D m hi
  have total : (∑ q ∈ D, primitiveCoefficient q m)+(∑ q ∈ S, primitiveCoefficient q m) =
        (localDensity M m:ℂ) := by
    rw [← divisor_spectrum M m]
    exact sum_sdiff sub
  have count := congrArg Complex.re total
  simp only [Complex.add_re,Complex.ofReal_re] at count
  have upper := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans err)
  change (1/8192:ℝ) ≤ (∑ q ∈ S, primitiveCoefficient q m).re
  linarith [uniform_local_density M m]

end ResidueCounts

end Arithmetic


section SingularIntegral

open MeasureTheory Set FourierTransform
open scoped Convolution FourierTransform

private theorem arc_interval_congr {a b : ℝ} (h : a ≤ b) {f g : ℝ → ℂ}
    (eq : ∀ x ∈ Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
  simp only [integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo eq

private noncomputable def oneDensity : ℝ → ℂ :=
  (Ioo (0:ℝ) 1).indicator (fun x => ((1/6*x^((1:ℝ)/6-1):ℝ):ℂ))

private theorem oneDensity_int : Integrable oneDensity := by
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  have h : IntegrableOn (fun x : ℝ => x^((1:ℝ)/6-1)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mpr (by norm_num)
  exact (h.const_mul (1/6:ℝ)).ofReal

private theorem oneDensity_nonpos {z : ℝ} (hz : z ≤ 0) : oneDensity z = 0 :=
  indicator_of_notMem (fun h => (not_lt_of_ge hz) h.1) _

private theorem oneDensity_open {z : ℝ} (h : z ∈ Ioo (0:ℝ) 1) :
    oneDensity z = ((1/6*z^((1:ℝ)/6-1):ℝ):ℂ) := indicator_of_mem h _

private theorem oneDensity_fourier (t : ℝ) : 𝓕 oneDensity t = broadIntegral (-t) := by
  let g (x : ℝ) : ℂ := Complex.exp (↑(-2*Real.pi*x*t:ℝ)*Complex.I)*oneDensity x
  have restrict : (∫ x, g x) = ∫ x in (0:ℝ)..1, g x := by
    rw [intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro x out
    simp [g,oneDensity,indicator_of_notMem out]
  have subst := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a:=(0:ℝ)) (b:=1) (f:=fun x:ℝ => x^6) (f':=fun x:ℝ => 6*x^5) (g:=g)
    (by fun_prop) (fun x _ => by simpa using hasDerivAt_pow 6 x)
    (fun x hx => by
      have hx' : 0 < x := by simpa using hx.1
      positivity)
  simp only [zero_pow (by decide : 6≠0),one_pow] at subst
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, g x) = _
  rw [restrict,←subst]
  apply arc_interval_congr (by norm_num)
  intro x hx
  have xp := hx.1
  have xh : x^6 ∈ Ioo (0:ℝ) 1 := ⟨pow_pos xp _,pow_lt_one₀ xp.le hx.2 (by decide)⟩
  have prod : (6*x^5)*(1/6*(x^6)^((1:ℝ)/6-1))=1 := by
    rw [←Real.rpow_natCast_mul xp.le]
    norm_num
    field_simp
  dsimp only [g,sixthPhase,Function.comp_apply]
  rw [oneDensity_open xh,Complex.real_smul]
  have exp_eq : Complex.exp (↑(-2*Real.pi*x^6*t:ℝ)*Complex.I) =
      Complex.exp (Complex.I*↑(2*Real.pi*(-t)*x^6:ℝ)) := by congr 1; push_cast; ring
  rw [exp_eq,mul_left_comm,←Complex.ofReal_mul,prod,Complex.ofReal_one,mul_one]

/-- The n-th entry is the density of a sum of n+1 independent sixth powers. -/
private noncomputable def powerDensity : ℕ → ℝ → ℂ
  | 0 => oneDensity
  | n+1 => oneDensity ⋆[ContinuousLinearMap.mul ℂ ℂ] powerDensity n

private theorem powerDensity_int (n : ℕ) : Integrable (powerDensity n) := by
  induction n with
  | zero => exact oneDensity_int
  | succ n ih => exact oneDensity_int.integrable_convolution _ ih

private theorem powerDensity_fourier (n : ℕ) (t : ℝ) :
    𝓕 (powerDensity n) t = broadIntegral (-t)^(n+1) := by
  induction n with
  | zero => simpa [powerDensity] using oneDensity_fourier t
  | succ n ih =>
    rw [powerDensity,Real.fourier_mul_convolution_eq oneDensity_int (powerDensity_int n),
      oneDensity_fourier,ih,pow_succ (broadIntegral (-t)) (n+1), mul_comm]

private theorem powerDensity_nonpos (n : ℕ) {z : ℝ} (hz : z ≤ 0) : powerDensity n z = 0 := by
  induction n generalizing z with
  | zero => exact oneDensity_nonpos hz
  | succ n ih =>
    rw [powerDensity,convolution_def]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    change oneDensity x * powerDensity n (z-x) = 0
    rcases le_or_gt x 0 with h | h
    · rw [oneDensity_nonpos h,zero_mul]
    · rw [ih (by linarith),mul_zero]

private theorem scaled_beta {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    (∫ x in Ioo 0 z, ((x^(a-1)*(z-x)^(b-1):ℝ):ℂ)) =
      ((z^(a+b-1)*(Real.Gamma a*Real.Gamma b/Real.Gamma (a+b)):ℝ):ℂ) := by
  let f (x : ℝ) := ((x^(a-1)*(z-x)^(b-1):ℝ):ℂ)
  let g (x : ℝ) := ((x^(a-1)*(1-x)^(b-1):ℝ):ℂ)
  let K := z^((a-1)+(b-1))
  have beta : (∫ x in (0:ℝ)..1, g x) =
      ((Real.Gamma a*Real.Gamma b/Real.Gamma (a+b):ℝ):ℂ) := calc
    _ = Complex.betaIntegral a b := by
      apply arc_interval_congr (by norm_num)
      intro x hx
      dsimp [g]
      rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
      push_cast
      rfl
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb,←Complex.ofReal_add]
      simp only [Complex.Gamma_ofReal,Complex.ofReal_div,Complex.ofReal_mul]
  have scale : (∫ x in (0:ℝ)..1, f (z*x)) = (K:ℂ)*(∫ x in (0:ℝ)..1, g x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply arc_interval_congr (by norm_num)
    intro x hx
    change (( (z*x)^(a-1)*(z-z*x)^(b-1):ℝ):ℂ) = (K:ℂ)*_
    rw [show z-z*x=z*(1-x) by ring,
      Real.mul_rpow hz.le hx.1.le,Real.mul_rpow hz.le (sub_nonneg.mpr hx.2.le)]
    dsimp only [K,g]
    rw [Real.rpow_add hz]
    push_cast
    ring
  have trans := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) f z
  simp only [mul_zero,mul_one,Complex.real_smul] at trans
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hz.le]
  change (∫ x in (0:ℝ)..z, f x) = _
  rw [←trans,scale,beta]
  have factor : z*K=z^(a+b-1) := calc
    _ = z^(1:ℝ)*z^((a-1)+(b-1)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hz]; congr 1; ring
  rw [←mul_assoc,← Complex.ofReal_mul,factor,Complex.ofReal_mul]

private noncomputable def gammaWeight (n : ℕ) : ℝ :=
  Real.Gamma (7/6)^ (n+1) / Real.Gamma (((n:ℝ)+1)/6)

private theorem gamma_seventh : Real.Gamma (7/6) = (1/6)*Real.Gamma (1/6) := by
  convert Real.Gamma_add_one (by norm_num : (1/6:ℝ)≠0) using 1; norm_num

private theorem gammaWeight_zero : gammaWeight 0 = 1/6 := by
  simp only [gammaWeight,Nat.cast_zero,zero_add,pow_one,gamma_seventh]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/6)).ne']

private theorem gammaWeight_step (n : ℕ) :
    (1/6)*gammaWeight n*(Real.Gamma (1/6)*Real.Gamma (((n:ℝ)+1)/6)/
      Real.Gamma (1/6+((n:ℝ)+1)/6)) = gammaWeight (n+1) := by
  let v := ((n:ℝ)+1)/6
  have vpos : 0 < v := by dsimp [v]; positivity
  have gv := (Real.Gamma_pos_of_pos vpos).ne'
  have guv := (Real.Gamma_pos_of_pos (show 0 < 1/6+v by positivity)).ne'
  have idx : ((n:ℝ)+1+1)/6=1/6+v := by dsimp only [v]; ring
  simp only [gammaWeight,Nat.cast_add,Nat.cast_one,idx]
  change (1/6)*(_ / Real.Gamma v)*(_*Real.Gamma v / Real.Gamma (1/6+v))=_
  rw [pow_succ (Real.Gamma (7/6)) (n+1)]
  field_simp
  rw [gamma_seventh]
  ring

private theorem powerDensity_open (n : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    powerDensity n z = ((gammaWeight n*z^(((n:ℝ)+1)/6-1):ℝ):ℂ) := by
  induction n generalizing z with
  | zero => simpa only [powerDensity,gammaWeight_zero,Nat.cast_zero,zero_add] using oneDensity_open hz
  | succ n ih =>
    let a := (1:ℝ)/6
    let b := ((n:ℝ)+1)/6
    have hp : 0 < a := by norm_num [a]
    have hq : 0 < b := by dsimp [b]; positivity
    have comp : powerDensity (n+1) z =
        ∫ x in Ioo 0 z, oneDensity x*powerDensity n (z-x) := by
      rw [powerDensity,convolution_def]
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro x hx
      change oneDensity x * powerDensity n (z-x) = 0
      by_cases h : 0 < x
      · have zx : z-x ≤ 0 := by
          by_contra! bad
          exact hx ⟨h,by linarith⟩
        rw [powerDensity_nonpos n zx,mul_zero]
      · rw [oneDensity_nonpos (le_of_not_gt h),zero_mul]
    have local_eq : (∫ x in Ioo 0 z, oneDensity x*powerDensity n (z-x)) =
        ((a*gammaWeight n:ℝ):ℂ)*
          ∫ x in Ioo 0 z, ((x^(a-1)*(z-x)^(b-1):ℝ):ℂ) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have h1 : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans hz.2⟩
      have h2 : z-x ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2,by linarith [hx.1,hz.2]⟩
      dsimp only
      rw [oneDensity_open h1,ih h2]
      dsimp only [a,b]
      push_cast
      ring
    rw [comp,local_eq,scaled_beta hp hq hz.1,←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have ex : a+b-1=(((n+1:ℕ):ℝ)+1)/6-1 := by dsimp only [a,b]; push_cast; ring
    rw [ex,← gammaWeight_step n]
    dsimp only [a,b]
    ring

private theorem powerDensity_continuousAt (n : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (powerDensity n) z := by
  have hc : ContinuousAt (fun x:ℝ => ((gammaWeight n*x^(((n:ℝ)+1)/6-1):ℝ):ℂ)) z := by
    exact Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const z _ (Or.inl hz.1.ne')))
  apply hc.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
  exact powerDensity_open n hx

private theorem broad_int_signed :
    Integrable (fun t => broadIntegral t^19) := by
  have h := (broad_tail_moment_int 1 le_rfl).1
  have hp : IntegrableOn (fun t => broadIntegral t^19) (Ioi 1) := by
    apply h.mono' (broad_continuous.pow 19).aestronglyMeasurable
    filter_upwards with t
    change ‖broadIntegral t^19‖ ≤ _
    rw [norm_pow]
    exact le_add_of_nonneg_right (by positivity)
  have hm : IntegrableOn (fun t => broadIntegral (-t)^19) (Ioi 1) := by
    apply h.mono' ((broad_continuous.comp continuous_neg).pow 19).aestronglyMeasurable
    filter_upwards with t
    change ‖broadIntegral (-t)^19‖ ≤ _
    rw [norm_pow]
    exact le_add_of_nonneg_left (by positivity)
  have left : IntegrableOn (fun t => broadIntegral t^19) (Iio (-1)) := by
    rw [← (Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [neg_preimage,neg_Iio,neg_neg,Function.comp_def] using hm
  have mid : IntegrableOn (fun t => broadIntegral t^19) (Icc (-1) 1) :=
    (broad_continuous.pow 19).integrableOn_Icc
  have cover : Iio (-1:ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
    ext x
    simp only [mem_union,mem_Iio,mem_Icc,mem_Ioi,mem_univ,iff_true]
    rcases lt_or_ge x (-1) with h | h
    · exact Or.inl (Or.inl h)
    rcases le_or_gt x 1 with h' | h'
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact Or.inr h'
  rw [← integrableOn_univ,←cover]
  exact (left.union mid).union hp

/-- The oscillatory integrand at target z after the change of scale t=P^6 beta. -/
noncomputable def archKernel (z t : ℝ) : ℂ :=
  Complex.exp (↑(-2*Real.pi*t*z:ℝ)*Complex.I)*broadIntegral t^19

theorem archKernel_norm (z t : ℝ) : ‖archKernel z t‖ = ‖broadIntegral t‖^19 := by
  simp only [archKernel,norm_mul,norm_pow,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem archKernel_continuous (z : ℝ) : Continuous (archKernel z) := by
  unfold archKernel
  have h := broad_continuous
  fun_prop

theorem archKernel_integrable (z : ℝ) : Integrable (archKernel z) := by
  apply broad_int_signed.norm.mono' (archKernel_continuous z).aestronglyMeasurable
  filter_upwards with t
  simp only [archKernel_norm,norm_pow,le_refl]

/-- Fourier inversion identifies the singular integral pointwise below the first
summand cutoff, where the convolution of the power densities is explicit. -/
private theorem archKernel_integral {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    (∫ t, archKernel z t) = ((gammaWeight 18*z^(13/6:ℝ):ℝ):ℂ) := by
  have F : 𝓕 (powerDensity 18) = fun t => broadIntegral (-t)^19 := by
    ext t; exact powerDensity_fourier 18 t
  have hF : Integrable (𝓕 (powerDensity 18)) := by
    rw [F]
    exact ((Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp
      (broad_continuous.pow 19).aestronglyMeasurable).mpr broad_int_signed
  have inv := (powerDensity_int 18).fourier_fourierInv_eq hF (powerDensity_continuousAt 18 hz)
  have G : 𝓕⁻ (powerDensity 18) = fun t => broadIntegral t^19 := by
    ext t
    rw [Real.fourierInv_eq_fourier_neg,F]
    simp only [neg_neg]
  rw [G,Real.fourier_real_eq_integral_exp_smul] at inv
  change (∫ t, archKernel z t) = powerDensity 18 z at inv
  rw [inv,powerDensity_open 18 hz]
  norm_num

private theorem gamma_uniform : (1/64:ℝ) ≤ Real.Gamma (7/6)^18 := by
  let G := Real.Gamma (7/6)
  have gp : 0 < G := Real.Gamma_pos_of_pos (by norm_num)
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s:=1/2) (t:=7/6) (a:=1/4) (b:=3/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1:ℝ)/4*(1/2)+3/4*(7/6)=1 by norm_num,Real.Gamma_one,Real.Gamma_one_half_eq] at h
  change 1 ≤ (Real.sqrt Real.pi)^(1/4:ℝ)*G^(3/4:ℝ) at h
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h 24
  rw [one_pow,mul_pow,←Real.rpow_mul_natCast (Real.sqrt_nonneg _),←Real.rpow_mul_natCast gp.le] at p
  norm_num at p
  have cube : (Real.sqrt Real.pi)^6=Real.pi^3 := by
    rw [show 6=2*3 by decide,pow_mul,Real.sq_sqrt Real.pi_pos.le]
  rw [cube] at p
  have pi3 : Real.pi^3 ≤ 64 := (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 3).trans_eq (by norm_num)
  have hh := p.trans (mul_le_mul_of_nonneg_right pi3 (pow_nonneg gp.le 18))
  change (1/64:ℝ) ≤ G^18
  linarith

private theorem gammaWeight_eighteen : gammaWeight 18 = (36/91)*Real.Gamma (7/6)^18 := by
  have p := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<7/6)).ne'
  have g1 : Real.Gamma (13/6) = (7/6)*Real.Gamma (7/6) := by
    convert Real.Gamma_add_one (by norm_num : (7/6:ℝ)≠0) using 1; norm_num
  have g2 : Real.Gamma (19/6) = (13/6)*Real.Gamma (13/6) := by
    convert Real.Gamma_add_one (by norm_num : (13/6:ℝ)≠0) using 1; norm_num
  norm_num only [gammaWeight,Nat.cast_ofNat,show (18:ℝ)+1=19 by norm_num]
  rw [g2,g1]
  field_simp
  ring

/-- Uniform numerical lower bound in the range of the Waring target. -/
private theorem density_eighteen_lower {z : ℝ} (hz : 3/8 ≤ z) (hz1 : z < 1) :
    (1/4096:ℝ) ≤ (powerDensity 18 z).re := by
  have zp : 0 < z := by linarith
  rw [powerDensity_open 18 ⟨zp,hz1⟩,Complex.ofReal_re,gammaWeight_eighteen]
  have exp : (((18:ℕ):ℝ)+1)/6-1=13/6 := by norm_num
  rw [exp]
  have zpow : z^3 ≤ z^(13/6:ℝ) := by
    rw [← Real.rpow_natCast z 3]
    exact Real.rpow_le_rpow_of_exponent_ge' zp.le hz1.le (by norm_num) (by norm_num)
  have three := (pow_le_pow_left₀ (by norm_num : 0≤(3/8:ℝ)) hz 3).trans zpow
  exact (show (1/4096:ℝ) ≤ (36/91*(1/64))*(3/8)^3 by norm_num).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left gamma_uniform (by norm_num)) three (by norm_num)
      (mul_nonneg (by norm_num) (pow_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le _)))

/-- The exact real singular integral for nineteen sixth powers below the first cutoff. -/
theorem singular_integral_value {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    (∫ t, archKernel z t) = ((((36/91)*Real.Gamma (7/6)^18)*z^(13/6:ℝ):ℝ):ℂ) := by
  rw [archKernel_integral hz,gammaWeight_eighteen]

theorem singular_integral_lower {z : ℝ} (hz : 3/8 ≤ z) (hz1 : z < 1) :
    (1/4096:ℝ) ≤ (∫ t, archKernel z t).re := by
  have h : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith,hz1⟩
  have e : (∫ t, archKernel z t) = powerDensity 18 z := by
    rw [archKernel_integral h,powerDensity_open 18 h]
    norm_num
  rw [e]
  exact density_eighteen_lower hz hz1

private theorem broad_neg_conj (t : ℝ) : broadIntegral (-t) = starRingEnd ℂ (broadIntegral t) := by
  simp only [broadIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  dsimp only [sixthPhase]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

private theorem archKernel_neg_conj (z t : ℝ) :
    archKernel z (-t) = starRingEnd ℂ (archKernel z t) := by
  simp only [archKernel,map_mul,map_pow,← Complex.exp_conj,Complex.conj_I,
    Complex.conj_ofReal,broad_neg_conj]
  congr 2
  push_cast
  ring

noncomputable def archSlice (T z : ℝ) : ℂ := ∫ t in -T..T, archKernel z t

theorem archSlice_im {T : ℝ} (hT : 0 ≤ T) (z : ℝ) : (archSlice T z).im = 0 := by
  have real_slice : starRingEnd ℂ (archSlice T z) = archSlice T z := calc
    _ = ∫ t in -T..T, starRingEnd ℂ (archKernel z t) := by
      simp only [archSlice,intervalIntegral.integral_of_le (neg_le_self hT),integral_conj]
    _ = ∫ t in -T..T, archKernel z (-t) := by simp_rw [archKernel_neg_conj]
    _ = _ := by rw [intervalIntegral.integral_comp_neg,neg_neg,archSlice]
  have inner := congrArg Complex.im real_slice
  simp only [Complex.conj_im] at inner
  linarith

theorem archSlice_tail {T : ℝ} (hT : 1 ≤ T) (z : ℝ) :
    ‖(∫ t, archKernel z t)-archSlice T z‖ ≤ 2^19*T^(-(13:ℝ)/6) := by
  let f := archKernel z
  have integ := archKernel_integrable z
  have cut := integral_add_compl (μ:=volume) (s:=Ioc (-T) T) measurableSet_Ioc integ
  have co : (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T := by
    ext t
    change (¬ (-T < t ∧ t ≤ T)) ↔ t ≤ -T ∨ T < t
    grind
  have disj : Disjoint (Iic (-T)) (Ioi T) := disjoint_left.mpr (by
    intro x hx hy
    change x ≤ -T at hx
    change T < x at hy
    linarith)
  rw [co,setIntegral_union disj measurableSet_Ioi integ.integrableOn integ.integrableOn] at cut
  change (∫ t in Ioc (-T) T, f t)+((∫ t in Iic (-T), f t)+(∫ t in Ioi T, f t)) =
    ∫ t, f t at cut
  have diff : (∫ t, f t)-archSlice T z=(∫ t in Iic (-T), f t)+(∫ t in Ioi T, f t) := by
    rw [←cut,archSlice,intervalIntegral.integral_of_le (by linarith : -T≤T)]
    change _-(∫ t in Ioc (-T) T, f t)=_
    abel
  change ‖(∫ t, f t)-archSlice T z‖ ≤ _
  rw [diff]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)).trans
  simp only [f,archKernel_norm]
  rw [←integral_comp_neg_Ioi T (fun t => ‖broadIntegral t‖^19),add_comm]
  have intpos : Integrable (fun t => ‖broadIntegral t‖^19) := by
    simpa only [norm_pow] using broad_int_signed.norm
  have intneg : Integrable (fun t => ‖broadIntegral (-t)‖^19) :=
    ((Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp
      (broad_continuous.norm.pow 19).aestronglyMeasurable).mpr intpos
  rw [←integral_add intpos.integrableOn intneg.integrableOn]
  exact broad_tail_moment T hT

theorem archSlice_lower {T z : ℝ} (big : 2^240 ≤ T) (hz : 3/8 ≤ z) (hz1 : z < 1) :
    (1/8192:ℝ) ≤ (archSlice T z).re := by
  have T1 : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 2^240).trans big
  have tail := archSlice_tail T1 z
  have decay : T^(-(13:ℝ)/6) ≤ 1/(2:ℝ)^240 := calc
    _ ≤ T^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le T1 (by norm_num)
    _ = 1/T := by rw [Real.rpow_neg (by linarith),Real.rpow_one,one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) big
  have err := tail.trans (mul_le_mul_of_nonneg_left decay (by positivity))
  have realerr := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans err)
  rw [Complex.sub_re] at realerr
  norm_num at realerr
  linarith [singular_integral_lower hz hz1]

/-- The product of the two truncated factors has a uniform positive real part. -/
theorem singular_product_lower {Q : ℕ} {T z : ℝ} (qbig : 2^240 ≤ Q)
    (big : 2^240 ≤ T) (hz : 3/8 ≤ z) (hz1 : z < 1) (m : ℤ) :
    (1/2^26:ℝ) ≤ ((∑ q ∈ Finset.Icc 1 Q, Arithmetic.primitiveCoefficient q m)*archSlice T z).re := by
  rw [Complex.mul_re,archSlice_im (by linarith [(by norm_num : (0:ℝ)≤2^240)] : 0 ≤ T),mul_zero,sub_zero]
  have ha := Arithmetic.truncated_singular_lower qbig m
  have hb := archSlice_lower big hz hz1
  exact (show (1/2^26:ℝ) = 1/8192*(1/8192) by norm_num).le.trans
    (mul_le_mul ha hb (by norm_num) ((by norm_num : (0:ℝ)≤1/8192).trans ha))

end SingularIntegral

namespace Weyl

/- The signed-shift count, the divisor-square estimate and the spacing
argument adapt @JohannesDav's PR 166322. Five differences leave the
linear phase with coefficient 6! times the product of the shifts. The
dyadic choices below give an explicit saving from binary exponent 1600. -/

section

/-- Outside arcs of radius K/(qP^6), Dirichlet supplies a reduced rational
with denominator in the interval needed by the normalized Weyl estimate. -/
theorem minor_dirichlet (P K : ℕ) (α : ℝ) (hK : 0<K) (hKP : K ≤ P^6)
    (outside : ∀ r : ℚ, r.den < K → K/(P:ℝ)^6 < |r.den*α-r.num|) :
    ∃ r : ℚ, K ≤ r.den ∧ r.den*K ≤ 2*P^6 ∧
        IsCoprime (r.den:ℤ) r.num ∧ |r.den*α-r.num| ≤ 1/(r.den:ℝ) := by
  let Q := P^6/K
  have hQ : 0<Q := Nat.div_pos hKP hK
  obtain ⟨r,close,den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hr := r.pos
  have qr : (0:ℝ)<r.den := by exact_mod_cast hr
  have kk : (0:ℝ)<K := by exact_mod_cast hK
  have pp : (0:ℝ)<(P:ℝ)^6 := by exact_mod_cast hK.trans_le hKP
  have qrp : (0:ℝ)<(Q:ℝ)+1 := by positivity
  have dist : |r.den*α-r.num| ≤ 1/((Q:ℝ)+1) := calc
    _ = (r.den:ℝ)*|α-(r:ℝ)| := by
      rw [←abs_of_pos qr,←abs_mul]
      congr 1
      rw [Rat.cast_def]
      field_simp
      rw [abs_of_pos qr,mul_comm]
    _ ≤ (r.den:ℝ)*(1/(((Q:ℝ)+1)*r.den)) := mul_le_mul_of_nonneg_left close qr.le
    _ = _ := by field_simp
  have err : 1/((Q:ℝ)+1) ≤ K/(P:ℝ)^6 := by
    apply (div_le_div_iff₀ qrp pp).mpr
    have hd : P^6 ≤ K*(Q+1) := by
      have h := Nat.mod_add_div (P^6) K
      have hl := Nat.mod_lt (P^6) hK
      dsimp [Q]
      rw [Nat.mul_add,mul_one]
      omega
    exact_mod_cast (by simpa using hd : 1*P^6 ≤ K*(Q+1))
  have qlo : K≤r.den := by
    by_contra! h
    exact (outside r h).not_ge (dist.trans err)
  refine ⟨r,qlo,?_,?_,?_⟩
  · have hd := (Nat.mul_le_mul_right K den).trans (Nat.div_mul_le_self (P^6) K)
    omega
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced.symm)
  · apply dist.trans
    apply one_div_le_one_div_of_le qr
    exact_mod_cast (show r.den ≤ Q+1 by omega)

end

section

/-- Domain common to an interval and its shift. -/
def shiftDom (s : Finset ℤ) (h : ℤ) := s.filter (fun x => x+h ∈ s)

/-- Multiplicative difference of a complex phase. -/
noncomputable def shiftPhase (f : ℤ → ℂ) (h x : ℤ) := f (x+h) * (starRingEnd ℂ) (f x)

theorem correlation_identity {s H : Finset ℤ} (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    (∑ x ∈ s, f x) * (starRingEnd ℂ) (∑ x ∈ s, f x) =
      ∑ h ∈ H, ∑ x ∈ shiftDom s h, shiftPhase f h x := by
  classical
  have row (x : ℤ) (hx : x ∈ s) :
      (∑ h ∈ H with x+h ∈ s, shiftPhase f h x) = ∑ y ∈ s, f y * (starRingEnd ℂ) (f x) := by
    apply Finset.sum_bij' (fun h _ => x+h) (fun y _ => y-x)
    · intro h hh
      exact (Finset.mem_filter.mp hh).2
    · intro y hy
      exact Finset.mem_filter.mpr ⟨cover x hx y hy, by simpa using hy⟩
    · intro h _
      omega
    · intro y _
      omega
    · intro h _
      rfl
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, f y * (starRingEnd ℂ) (f x) := by
      rw [map_sum, Finset.mul_sum]
      simp_rw [Finset.sum_mul]
    _ = ∑ x ∈ s, ∑ h ∈ H, if x+h ∈ s then shiftPhase f h x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← row x hx, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [shiftDom, Finset.sum_filter]

theorem single_weyl_difference {s H : Finset ℤ} (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    ‖∑ x ∈ s, f x‖^2 ≤ ∑ h ∈ H, ‖∑ x ∈ shiftDom s h, shiftPhase f h x‖ := by
  have h := congrArg norm (correlation_identity f cover)
  rw [norm_mul, RCLike.norm_conj, ← sq] at h
  rw [h]
  exact norm_sum_le _ _

/-- Positive sum over all ordered shift choices, evaluated by recursion. -/
noncomputable def diffNorm (H : Finset ℤ) : ℕ → Finset ℤ → (ℤ → ℂ) → ℝ
  | 0, s, f => ‖∑ x ∈ s, f x‖
  | j+1, s, f => ∑ h ∈ H, diffNorm H j (shiftDom s h) (shiftPhase f h)

private theorem sum_pow_twoPow {ι : Type*} (H : Finset ι) (v : ι → ℝ) (r : ℕ) :
    (∑ i ∈ H, v i)^(2^r) ≤ (H.card:ℝ)^(2^r-1) * ∑ i ∈ H, (v i)^(2^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : 0 < 2^r := by positivity
    have cauchy := Finset.sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℝ)) (fun i => (v i)^(2^r))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cauchy
    by_cases hz : r = 0
    · subst r
      simpa using cauchy
    have hex : Even (2^r) := Even.pow_of_ne_zero (by decide : Even 2) hz
    have hm : 0 ≤ (∑ i ∈ H, v i)^(2^r) := hex.pow_nonneg _
    have hexp : 2^(r+1)-1 = (2^r-1)*2+1 := by rw [pow_succ]; omega
    calc
      _ = ((∑ i ∈ H, v i)^(2^r))^2 := by rw [pow_succ, pow_mul]
      _ ≤ ((H.card:ℝ)^(2^r-1) * ∑ i ∈ H, (v i)^(2^r))^2 := by gcongr
      _ = (H.card:ℝ)^((2^r-1)*2) * (∑ i ∈ H, (v i)^(2^r))^2 := by rw [mul_pow, pow_mul]
      _ ≤ (H.card:ℝ)^((2^r-1)*2) * ((H.card:ℝ) * ∑ i ∈ H, ((v i)^(2^r))^2) :=
        mul_le_mul_of_nonneg_left cauchy (by positivity)
      _ = _ := by rw [hexp, pow_succ, mul_assoc]; simp only [pow_succ (2:ℕ) r, pow_mul]

/-- The shift-count exponent obtained by successive Cauchy–Schwarz bounds. -/
def weylExponent : ℕ → ℕ
  | 0 => 0
  | r+1 => 2^r-1+weylExponent r

theorem iterated_weyl_difference {s H : Finset ℤ} (r : ℕ) (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    ‖∑ x ∈ s, f x‖^(2^r) ≤ (H.card:ℝ)^(weylExponent r) * diffNorm H r s f := by
  induction r generalizing s f with
  | zero => simp [weylExponent, diffNorm]
  | succ r ih =>
    let v (h : ℤ) := ‖∑ x ∈ shiftDom s h, shiftPhase f h x‖
    have hv := single_weyl_difference f cover
    have inner (h : ℤ) : (v h)^(2^r) ≤ (H.card:ℝ)^(weylExponent r) *
        diffNorm H r (shiftDom s h) (shiftPhase f h) := by
      apply ih
      intro x hx y hy
      exact cover x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    calc
      _ = (‖∑ x ∈ s, f x‖^2)^(2^r) := by rw [← pow_mul]; congr 1; omega
      _ ≤ (∑ h ∈ H, v h)^(2^r) := pow_le_pow_left₀ (by positivity) hv _
      _ ≤ _ := sum_pow_twoPow H v r
      _ ≤ (H.card:ℝ)^(2^r-1) * ∑ h ∈ H, (H.card:ℝ)^(weylExponent r) *
            diffNorm H r (shiftDom s h) (shiftPhase f h) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun h _ => inner h
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← pow_add]; rfl

/-- Five Weyl differences for a degree-six phase, before the final
geometric-progression estimate. This holds for arbitrary complex weights. -/
theorem fifth_weyl_difference {s H : Finset ℤ} (f : ℤ → ℂ)
    (cover : ∀ x ∈ s, ∀ y ∈ s, y-x ∈ H) :
    ‖∑ x ∈ s, f x‖^32 ≤ (H.card:ℝ)^26 * diffNorm H 5 s f := by
  simpa [weylExponent] using iterated_weyl_difference 5 f cover
open Polynomial

/-- Additive difference of an integer polynomial with step h. -/
noncomputable def polynomialDiff (h : ℤ) (p : ℤ[X]) : ℤ[X] := taylor h p - p

theorem polynomialDiff_eval (h x : ℤ) (p : ℤ[X]) :
    (polynomialDiff h p).eval x = p.eval (x+h) - p.eval x := by
  simp [polynomialDiff, taylor_eval]

/-- Differencing a polynomial of degree at most d+1 lowers the degree bound
by one and multiplies the old top coefficient by (d+1)h. Zero shifts are allowed. -/
theorem polynomialDiff_top (p : ℤ[X]) (h : ℤ) (d : ℕ) (hd : p.natDegree ≤ d+1) :
    (polynomialDiff h p).natDegree ≤ d ∧
    (polynomialDiff h p).coeff d = (d+1:ℕ) * h * p.coeff (d+1) := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [polynomialDiff, coeff_sub]
    by_cases he : n = p.natDegree
    · subst n
      simp
    · have hp : p.natDegree < n := by omega
      simp [coeff_eq_zero_of_natDegree_lt hp,
        coeff_eq_zero_of_natDegree_lt (show (taylor h p).natDegree < n by simpa using hp)]
  · have small : (hasseDeriv d p).natDegree ≤ 1 := by
      have := natDegree_hasseDeriv_le p d
      omega
    have linear := eq_X_add_C_of_natDegree_le_one small
    rw [polynomialDiff, coeff_sub, taylor_coeff]
    conv_lhs => lhs; rw [linear, eval_add, eval_mul, eval_C, eval_X, eval_C]
    simp [hasseDeriv_coeff, Nat.add_comm, Nat.choose_succ_self_right]
    ring

noncomputable def iteratedPolynomialDiff (p : ℤ[X]) (steps : List ℤ) : ℤ[X] :=
  steps.foldl (fun q h => polynomialDiff h q) p

theorem iteratedPolynomialDiff_top (p : ℤ[X]) (steps : List ℤ) (d : ℕ)
    (hd : p.natDegree ≤ d+steps.length) :
    (iteratedPolynomialDiff p steps).natDegree ≤ d ∧
    (iteratedPolynomialDiff p steps).coeff d =
      ((d+1).ascFactorial steps.length : ℕ) * steps.prod * p.coeff (d+steps.length) := by
  induction steps generalizing p with
  | nil => simpa [iteratedPolynomialDiff] using hd
  | cons h t ih =>
    have bound : p.natDegree ≤ (d+t.length)+1 := by simpa [Nat.add_assoc] using hd
    obtain ⟨hdeg,hcoeff⟩ := polynomialDiff_top p h (d+t.length) bound
    obtain ⟨deg,coeff⟩ := ih (polynomialDiff h p) hdeg
    refine ⟨deg,?_⟩
    change (iteratedPolynomialDiff (polynomialDiff h p) t).coeff d = _
    rw [coeff,hcoeff,List.length_cons,List.prod_cons,Nat.ascFactorial_succ]
    rw [show d + (t.length + 1) = (d+t.length)+1 by omega]
    push_cast
    ring

theorem fifth_polynomial_phase (steps : List ℤ) (nsteps : steps.length = 5) :
    ∃ c : ℤ, ∀ x : ℤ, (iteratedPolynomialDiff (X^6) steps).eval x =
      720 * steps.prod * x + c := by
  have hd : (X^6 : ℤ[X]).natDegree ≤ 1+steps.length := by simp [nsteps]
  obtain ⟨deg,coeff⟩ := iteratedPolynomialDiff_top (X^6) steps 1 hd
  have lin := eq_X_add_C_of_natDegree_le_one deg
  refine ⟨(iteratedPolynomialDiff (X^6) steps).coeff 0, fun x => ?_⟩
  conv_lhs => rw [lin, eval_add, eval_mul, eval_C, eval_X, eval_C, coeff]
  norm_num [nsteps, Nat.ascFactorial]

theorem shiftPhase_fourier (p : ℤ[X]) (θ : AddCircle (1:ℝ)) (h x : ℤ) :
    shiftPhase (fun y => fourier (p.eval y) θ) h x =
      fourier ((polynomialDiff h p).eval x) θ := by
  rw [polynomialDiff_eval, sub_eq_add_neg, fourier_add, fourier_neg]
  rfl

theorem shiftDom_Ico (a b h : ℤ) :
    shiftDom (Finset.Ico a b) h = Finset.Ico (max a (a-h)) (min b (b-h)) := by
  ext x
  simp [shiftDom]
  omega

private theorem fourier_nat_mul (m : ℤ) (θ : AddCircle (1:ℝ)) (j : ℕ) :
    fourier (m*(j:ℤ)) θ = (fourier m θ)^j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Nat.cast_succ, mul_add, mul_one, fourier_add, ih, pow_succ]

private theorem linearPhase_sum (a b m c : ℤ) (θ : AddCircle (1:ℝ)) :
    ∑ x ∈ Finset.Ico a b, fourier (m*x+c) θ =
      fourier (m*a+c) θ * ∑ j ∈ Finset.range ((b-a).toNat), (fourier m θ)^j := by
  rw [Finset.mul_sum]
  apply Finset.sum_bij' (fun x _ => (x-a).toNat) (fun j _ => a+(j:ℤ))
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ico]
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    omega
  · intro j _
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    rw [← fourier_nat_mul, ← fourier_add, Int.toNat_of_nonneg (by omega)]
    congr 2
    ring

/-- The capped geometric-progression bound at frequency m, including the
resonant case where the fourier character equals 1. -/
noncomputable def geometricCap (P : ℕ) (θ : AddCircle (1:ℝ)) (m : ℤ) : ℝ :=
  if fourier m θ = 1 then P else min (P:ℝ) (2 / ‖fourier m θ - 1‖)

theorem linearPhase_bound (a b m c : ℤ) (P : ℕ) (hP : (b-a).toNat ≤ P)
    (θ : AddCircle (1:ℝ)) :
    ‖∑ x ∈ Finset.Ico a b, fourier (m*x+c) θ‖ ≤ geometricCap P θ m := by
  rw [linearPhase_sum, norm_mul, fourier_apply (n := m*a+c), Circle.norm_coe, one_mul]
  let z := fourier m θ
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  let k := (b-a).toNat
  have hsize : ‖∑ j ∈ Finset.range k, z^j‖ ≤ (P:ℝ) := calc
    _ ≤ ∑ j ∈ Finset.range k, ‖z^j‖ := norm_sum_le _ _
    _ = (k:ℝ) := by simp [norm_pow,hz]
    _ ≤ _ := by exact_mod_cast hP
  change ‖∑ j ∈ Finset.range k, z^j‖ ≤ if z=1 then (P:ℝ) else min (P:ℝ) (2/‖z-1‖)
  by_cases h1 : z=1
  · rw [if_pos h1]
    exact hsize
  · rw [if_neg h1]
    refine le_min hsize ((le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h1))).mpr ?_)
    rw [← norm_mul, geom_sum_mul]
    have ht := norm_sub_le (z^k) 1
    norm_num [norm_pow,hz] at ht
    exact ht

/-- The sum of a weight over all ordered lists of r shifts in H. -/
noncomputable def shiftSum (H : Finset ℤ) : ℕ → (List ℤ → ℝ) → ℝ
  | 0, w => w []
  | r+1, w => ∑ h ∈ H, shiftSum H r (fun tail => w (h::tail))

private theorem diffNorm_polynomial_bound (P : ℕ) (H : Finset ℤ) (θ : AddCircle (1:ℝ))
    (r : ℕ) (p : ℤ[X]) (a b : ℤ) (hP : (b-a).toNat ≤ P) (m : List ℤ → ℤ)
    (hlin : ∀ t : List ℤ, t.length = r → ∃ c : ℤ, ∀ x : ℤ,
      (iteratedPolynomialDiff p t).eval x = m t*x+c) :
    diffNorm H r (Finset.Ico a b) (fun x => fourier (p.eval x) θ) ≤
      shiftSum H r (fun t => geometricCap P θ (m t)) := by
  induction r generalizing p a b m with
  | zero =>
    obtain ⟨c,hc⟩ := hlin [] rfl
    change ‖∑ x ∈ Finset.Ico a b, fourier (p.eval x) θ‖ ≤ geometricCap P θ (m [])
    change ∀ x : ℤ, p.eval x = m []*x+c at hc
    simp_rw [hc]
    exact linearPhase_bound _ _ _ _ _ hP _
  | succ r ih =>
    change (∑ h ∈ H, _) ≤ ∑ h ∈ H, _
    apply Finset.sum_le_sum
    intro h _
    rw [shiftDom_Ico]
    have heq : shiftPhase (fun y => fourier (p.eval y) θ) h =
        fun x => fourier ((polynomialDiff h p).eval x) θ := funext (shiftPhase_fourier p θ h)
    rw [heq]
    refine ih _ _ _ ?_ (fun t => m (h::t)) ?_
    · omega
    · intro t ht
      exact hlin (h::t) (by simp [ht])

/-- Explicit fifth-difference Weyl inequality for ordinary sixth-power sums.
The terminal weight has frequency 720 times the product of the five shifts. -/
theorem sixth_power_weyl (P : ℕ) (θ : AddCircle (1:ℝ)) (a b : ℤ)
    (hP : (b-a).toNat ≤ P) :
    ‖∑ x ∈ Finset.Ico a b, fourier (x^6) θ‖^32 ≤
      (2*(P:ℝ))^26 * shiftSum (Finset.Ioo (-(P:ℤ)) (P:ℤ)) 5
        (fun t => geometricCap P θ (720*t.prod)) := by
  let H := Finset.Ioo (-(P:ℤ)) (P:ℤ)
  let f := fun x : ℤ => fourier (x^6) θ
  have cover : ∀ x ∈ Finset.Ico a b, ∀ y ∈ Finset.Ico a b, y-x ∈ H := by
    intro x hx y hy
    simp only [Finset.mem_Ico] at hx hy
    simp only [H,Finset.mem_Ioo]
    omega
  have hD := diffNorm_polynomial_bound P H θ 5 (X^6) a b hP
    (fun t => 720*t.prod) fifth_polynomial_phase
  have hcard : (H.card:ℝ) ≤ 2*(P:ℝ) := by
    have hc : H.card ≤ 2*P := by simp only [H,Int.card_Ioo]; omega
    exact_mod_cast hc
  have hnn (r : ℕ) (s : Finset ℤ) (g : ℤ → ℂ) : 0 ≤ diffNorm H r s g := by
    induction r generalizing s g with
    | zero => exact norm_nonneg _
    | succ r ih => exact Finset.sum_nonneg fun h _ => ih _ _
  apply (fifth_weyl_difference f cover).trans
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) hcard 26) _ (hnn ..) (by positivity)
  simpa [f] using hD

/-- Distance of a real phase to the nearest integer. -/
noncomputable def nearestDist (x : ℝ) : ℝ := |x - (round x : ℤ)|

theorem chord_ge_nearest (m : ℤ) (α : ℝ) :
    4 * nearestDist ((m:ℝ)*α) ≤ ‖fourier m (α : AddCircle (1:ℝ)) - 1‖ := by
  let x := (m:ℝ)*α
  let k := round x
  let t := x-(k:ℝ)
  have hsmall : |t| ≤ 1/2 := abs_sub_round x
  have arg : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le]
  have sine := Real.mul_abs_le_abs_sin arg
  rw [abs_mul,abs_of_pos Real.pi_pos] at sine
  have hpi : 2/Real.pi*(Real.pi*|t|) = 2*|t| := by field_simp
  rw [hpi] at sine
  have hphase : fourier m (α : AddCircle (1:ℝ)) =
      Complex.exp (Complex.I * (((2 * Real.pi * t : ℝ)) : ℂ)) := by
    rw [fourier_coe_apply]
    have hper := Complex.exp_int_mul_two_pi_mul_I k
    calc
      _ = Complex.exp (Complex.I * (((2*Real.pi*t:ℝ)):ℂ) +
            (k:ℂ) * (2*(Real.pi:ℂ)*Complex.I)) := by
        congr 1
        dsimp [t,x]
        push_cast
        ring
      _ = _ := by rw [Complex.exp_add, hper, mul_one]
  rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one, show 2*Real.pi*t/2 = Real.pi*t by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  change 4*|t| ≤ _
  linarith

/-- The weight arising in spacing estimates. At an integral phase the
untruncated reciprocal is represented by the cap itself. -/
noncomputable def spacingCap (P : ℕ) (x : ℝ) : ℝ :=
  if nearestDist x = 0 then P else min (P:ℝ) (1/(2*nearestDist x))

theorem geometricCap_le_spacingCap (P : ℕ) (α : ℝ) (m : ℤ) :
    geometricCap P (α : AddCircle (1:ℝ)) m ≤ spacingCap P ((m:ℝ)*α) := by
  have h := chord_ge_nearest m α
  by_cases hd : nearestDist ((m:ℝ)*α) = 0
  · simp only [spacingCap, hd, if_true, geometricCap]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hp : 0 < nearestDist ((m:ℝ)*α) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
  have hz : fourier m (α : AddCircle (1:ℝ)) ≠ 1 := by
    intro eq
    rw [eq, sub_self,norm_zero] at h
    linarith
  simp only [spacingCap,hd,if_false,geometricCap,hz]
  apply min_le_min_left
  have normpos : 0 < ‖fourier m (α : AddCircle (1:ℝ))-1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  apply (div_le_div_iff₀ normpos (by positivity)).mpr
  linarith

end

section

private theorem split_divisor {k : ℕ} (b : Fin k → ℕ) (d : ℕ) (hd : d ∣ ∏ j, b j) :
    ∃ v : Fin k → ℕ, (∀ j, v j ∣ b j) ∧ ∏ j, v j = d := by
  induction k generalizing d with
  | zero =>
    have : d = 1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    exact ⟨fun _ => 1, fun _ => one_dvd _, by simpa using this.symm⟩
  | succ k ih =>
    rw [Fin.prod_univ_succ] at hd
    obtain ⟨u,w,hu,hw,hdw⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨v,hv,hprod⟩ := ih (fun j => b j.succ) w hw
    refine ⟨Fin.cons u v, ?_, ?_⟩
    · exact fun j => Fin.cases hu (fun i => hv i) j
    · simpa [Fin.prod_univ_succ,hprod] using hdw.symm

/-- A common factor matrix refines any two ordered factorizations of a positive
integer. Its row and column products recover the two original tuples. -/
theorem factor_matrix {r k : ℕ} (a : Fin r → ℕ) (b : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (heq : ∏ i, a i = ∏ j, b j) :
    ∃ M : Fin r → Fin k → ℕ, (∀ i j, 0 < M i j) ∧
      (∀ i, ∏ j, M i j = a i) ∧ ∀ j, ∏ i, M i j = b j := by
  induction r generalizing b with
  | zero =>
    have hprod : ∏ j, b j = 1 := by simpa using heq.symm
    refine ⟨fun _ _ => 1, fun _ _ => Nat.zero_lt_one, fun i => i.elim0, fun j => ?_⟩
    have hd : b j ∣ ∏ i, b i := Finset.dvd_prod_of_mem b (Finset.mem_univ j)
    rw [hprod] at hd
    simp [Nat.eq_one_of_dvd_one hd]
  | succ r ih =>
    rw [Fin.prod_univ_succ] at heq
    have hdiv : a 0 ∣ ∏ j, b j := ⟨_,heq.symm⟩
    obtain ⟨v,hv,hvprod⟩ := split_divisor b _ hdiv
    choose w hw using hv
    have hvpos (j : Fin k) : 0 < v j := by
      have := hb j
      rw [hw j] at this
      exact Nat.pos_of_mul_pos_right this
    have hwpos (j : Fin k) : 0 < w j := by
      have := hb j
      rw [hw j] at this
      exact Nat.pos_of_mul_pos_left this
    have hrem : ∏ i : Fin r, a i.succ = ∏ j, w j := by
      simp_rw [hw] at heq
      rw [Finset.prod_mul_distrib,hvprod] at heq
      exact Nat.eq_of_mul_eq_mul_left (ha 0) heq
    obtain ⟨M,hpos,hrow,hcol⟩ := ih (fun i => a i.succ) w (fun i => ha i.succ) hwpos hrem
    refine ⟨Fin.cons v M, fun i => Fin.cases hvpos hpos i, fun i => Fin.cases hvprod hrow i, fun j => ?_⟩
    simpa [Fin.prod_univ_succ,hcol] using (hw j).symm

/-- The box of positive k-tuples with every coordinate bounded by X. -/
def factorBox (k X : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => Finset.Icc 1 X

/-- The tuples in the box whose product is precisely m. -/
def factorFiber (k X m : ℕ) : Finset (Fin k → ℕ) :=
  (factorBox k X).filter fun a => ∏ i, a i = m

private theorem mem_factorFiber {k X m : ℕ} {a : Fin k → ℕ} :
    a ∈ factorFiber k X m ↔ (∀ i, 0 < a i ∧ a i ≤ X) ∧ ∏ i, a i = m := by
  simp [factorFiber,factorBox,Fintype.mem_piFinset, Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]

/-- The square of the number of k-factor tuples is bounded by the number
of k²-factor tuples. Each tuple pair has an encoding whose row and column
products give a left inverse, so an arbitrary choice of factor matrix suffices. -/
theorem factorFiber_square_le (k X m : ℕ) (hm : m ≤ X) :
    (factorFiber k X m).card^2 ≤ (factorFiber (k*k) X m).card := by
  classical
  let A := ↥(factorFiber k X m)
  let B := ↥(factorFiber (k*k) X m)
  have enc (u : A × A) : ∃ w : B,
      (∀ i : Fin k, ∏ j : Fin k, w.val (finProdFinEquiv (i,j)) = u.1.val i) ∧
       ∀ j : Fin k, ∏ i : Fin k, w.val (finProdFinEquiv (i,j)) = u.2.val j := by
    have ax := mem_factorFiber.mp u.1.prop
    have bx := mem_factorFiber.mp u.2.prop
    obtain ⟨M,hpos,hr,hc⟩ := factor_matrix u.1.val u.2.val
      (fun i => (ax.1 i).1) (fun i => (bx.1 i).1) (ax.2.trans bx.2.symm)
    let g : Fin k × Fin k → ℕ := fun ij => M ij.1 ij.2
    let w : Fin (k*k) → ℕ := fun t => g (finProdFinEquiv.symm t)
    have hprod : ∏ t, w t = m := calc
      _ = ∏ ij, g ij := finProdFinEquiv.symm.prod_comp g
      _ = ∏ i, ∏ j, M i j := Fintype.prod_prod_type g
      _ = m := by simp_rw [hr]; exact ax.2
    have wp (t) : 0 < w t := hpos _ _
    have mp : 0 < m := hprod ▸ Finset.prod_pos (fun t _ => wp t)
    have hw : w ∈ factorFiber (k*k) X m := by
      refine mem_factorFiber.mpr ⟨fun t => ⟨wp t, ?_⟩,hprod⟩
      have ht : w t ∣ ∏ i, w i := Finset.dvd_prod_of_mem w (Finset.mem_univ t)
      rw [hprod] at ht
      exact (Nat.le_of_dvd mp ht).trans hm
    exact ⟨⟨w,hw⟩,by simpa only [w,Equiv.symm_apply_apply,g] using hr,
      by simpa only [w,Equiv.symm_apply_apply,g] using hc⟩
  choose pack row col using enc
  have hinj : Function.Injective pack := by
    intro u v h
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · rw [← row u i, h, row v i]
    · rw [← col u i, h, col v i]
  simpa [A,B,sq] using Fintype.card_le_of_injective pack hinj

/-- Positive tuples whose product is at most X. -/
def factorHyperbola (k X : ℕ) : Finset (Fin k → ℕ) :=
  (factorBox k X).filter fun v => ∏ i, v i ≤ X

/-- The positive hyperbola count from partitioning the last k coordinates
by their binary lengths. For a fixed vector of lengths, there are at most X tuples. -/
theorem factorHyperbola_card (k X : ℕ) :
    (factorHyperbola (k+1) X).card ≤ X*(X.log2+1)^k := by
  classical
  let S := factorHyperbola (k+1) X
  let tag (u : Fin (k+1) → ℕ) := fun j : Fin k => (u j.succ).log2
  let T := Fintype.piFinset fun _ : Fin k => Finset.range (X.log2+1)
  have prop {u : Fin (k+1) → ℕ} (hu : u ∈ S) :
      (∀ i, 0 < u i ∧ u i ≤ X) ∧ ∏ i, u i ≤ X := by
    simpa [S,factorHyperbola,factorBox,Fintype.mem_piFinset,
      Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero] using hu
  have maps : ∀ u ∈ S, tag u ∈ T := by
    intro u hu
    apply Fintype.mem_piFinset.mpr
    intro j
    rw [Finset.mem_range]
    have hj := (prop hu).1 j.succ
    have hx : X ≠ 0 := by omega
    have hjne : u j.succ ≠ 0 := by omega
    have hsmall := (Nat.le_log2 hjne).mp (le_rfl : (u j.succ).log2 ≤ _)
    exact Nat.lt_succ_of_le ((Nat.le_log2 hx).mpr (hsmall.trans hj.2))
  have fiber (b : Fin k → ℕ) (_hb : b ∈ T) : (S.filter (fun u => tag u = b)).card ≤ X := by
    let w (j : Fin k) := 2^(b j)
    let W := ∏ j, w j
    let bins : Fin (k+1) → Finset ℕ := Fin.cons (Finset.Icc 1 (X/W))
      (fun j => Finset.Ico (w j) (2*w j))
    have sub : S.filter (fun u => tag u=b) ⊆ Fintype.piFinset bins := by
      intro u hu
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hu
      have hu := prop mem
      have L (j : Fin k) : w j ≤ u j.succ ∧ u j.succ < 2*w j := by
        have tagj : (u j.succ).log2 = b j := congrFun eq j
        have hp := (hu.1 j.succ).1.ne'
        have low := (Nat.le_log2 hp).mp tagj.ge
        have high := (Nat.log2_lt hp).mp (Nat.lt_succ_of_le tagj.le)
        exact ⟨low,by simpa [w,pow_succ,mul_comm] using high⟩
      apply Fintype.mem_piFinset.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change u 0 ∈ Finset.Icc 1 (X/W)
        apply Finset.mem_Icc.mpr
        refine ⟨(hu.1 0).1, (Nat.le_div_iff_mul_le ?_).mpr ?_⟩
        · exact Finset.prod_pos fun _ _ => pow_pos (by decide) _
        · have hW : W ≤ ∏ j : Fin k, u j.succ := Finset.prod_le_prod' (fun j _ => (L j).1)
          have ht := hu.2
          rw [Fin.prod_univ_succ] at ht
          exact (Nat.mul_le_mul_left (u 0) hW).trans ht
      · exact Finset.mem_Ico.mpr (L j)
    calc
      _ ≤ (Fintype.piFinset bins).card := Finset.card_le_card sub
      _ = (X/W)*W := by
        rw [Fintype.card_piFinset,Fin.prod_univ_succ]
        simp [bins,Nat.card_Icc,Nat.card_Ico,W,two_mul]
      _ ≤ X := Nat.div_mul_le_self X W
  have bound := Finset.card_le_mul_card_image_of_maps_to maps X fiber
  simpa [T,S,Fintype.card_piFinset] using bound

theorem fifth_divisor_second_moment (X : ℕ) :
    ∑ m ∈ Finset.Icc 1 X, (factorFiber 5 X m).card^2 ≤ X*(X.log2+1)^24 := by
  classical
  have eq : (factorHyperbola 25 X).card = ∑ m ∈ Finset.Icc 1 X, (factorFiber 25 X m).card := by
    let val (u : Fin 25 → ℕ) := ∏ i, u i
    have maps : Set.MapsTo val (factorHyperbola 25 X : Set (Fin 25 → ℕ)) (Finset.Icc 1 X : Set ℕ) := by
      intro u hu
      have h := Finset.mem_filter.mp hu
      apply Finset.mem_Icc.mpr
      refine ⟨?_,h.2⟩
      change 0 < ∏ i, u i
      apply Finset.prod_pos
      intro i _
      exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h.1 i)).1
    rw [Finset.card_eq_sum_card_fiberwise maps]
    apply Finset.sum_congr rfl
    intro m hm
    congr 1
    ext u
    simp only [factorFiber,factorHyperbola,Finset.mem_filter,val]
    have := (Finset.mem_Icc.mp hm).2
    aesop
  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 X, (factorFiber 25 X m).card := by
      apply Finset.sum_le_sum
      intro m hm
      exact factorFiber_square_le 5 X m (Finset.mem_Icc.mp hm).2
    _ = _ := eq.symm
    _ ≤ _ := factorHyperbola_card 24 X

end

section

private theorem shiftSum_prod_eq (r : ℕ) (H : Finset ℤ) (w : ℤ → ℝ) :
    shiftSum H r (fun t => w t.prod) =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin r => H), w (∏ i, u i) := by
  classical
  induction r generalizing w with
  | zero => simp [shiftSum,Fintype.piFinset]
  | succ r ih =>
    change ∑ v ∈ H, shiftSum H r (fun t => w (v*t.prod)) = _
    have he (v : ℤ) : shiftSum H r (fun t => w (v*t.prod)) =
        ∑ u ∈ Fintype.piFinset (fun _ : Fin r => H), w (v*∏ i, u i) := ih (fun z => w (v*z))
    simp_rw [he]
    rw [← Finset.sum_product']
    let join (p : ℤ × (Fin r → ℤ)) : Fin (r+1) → ℤ := Fin.cons p.1 p.2
    let split (f : Fin (r+1) → ℤ) : ℤ × (Fin r → ℤ) := (f 0,fun i => f i.succ)
    apply Finset.sum_bij' (fun p _ => join p) (fun f _ => split f)
    · intro p hp
      obtain ⟨hv,ht⟩ := Finset.mem_product.mp hp
      exact Fintype.mem_piFinset.mpr (fun i => Fin.cases hv (Fintype.mem_piFinset.mp ht) i)
    · intro f hf
      have h := Fintype.mem_piFinset.mp hf
      exact Finset.mem_product.mpr ⟨h 0,Fintype.mem_piFinset.mpr (fun i => h i.succ)⟩
    · intro p _
      simp [split,join]
    · intro f _
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    · intro p _
      simp [join,Fin.prod_univ_succ]

private noncomputable def signedBox (k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ioo (-(P:ℤ)) (P:ℤ)

private def absProd {k : ℕ} (u : Fin k → ℤ) := ∏ i, (u i).natAbs

private theorem zeroShift_count (k P : ℕ) (hP : 0 < P) :
    ((signedBox k P).filter (fun u => absProd u=0)).card ≤ k*(2*P)^(k-1) := by
  classical
  let S := signedBox k P
  let H := Finset.Ioo (-(P:ℤ)) (P:ℤ)
  let Z (i : Fin k) := S.filter (fun u => u i=0)
  have cover : S.filter (fun u => absProd u=0) ⊆ Finset.univ.biUnion Z := by
    intro u hu
    obtain ⟨hs,hz⟩ := Finset.mem_filter.mp hu
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hs,by simpa using hi⟩⟩
  have h0 : (0:ℤ) ∈ H := by simp [H]; omega
  have hc : H.card ≤ 2*P := by simp only [H,Int.card_Ioo]; omega
  calc
    _ ≤ (Finset.univ.biUnion Z).card := Finset.card_le_card cover
    _ ≤ ∑ i : Fin k, (Z i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, (2*P)^(k-1) := by
      apply Finset.sum_le_sum
      intro i _
      have heq := Fintype.card_filter_piFinset_const_eq_of_mem H i h0
      simpa [Z,S,signedBox,H] using heq.trans_le (pow_le_pow_left' hc _)
    _ = _ := by simp

private theorem signed_fiber_count (k P X m : ℕ) (hm : 0 < m) (hmX : m ≤ X) :
    ((signedBox k P).filter (fun u => absProd u=m)).card ≤
      2^k * (factorFiber k X m).card := by
  classical
  let A := ↥((signedBox k P).filter (fun u => absProd u=m))
  have mem (u : A) : (fun i => (u.val i).natAbs) ∈ factorFiber k X m := by
    have hp : absProd u.val = m := (Finset.mem_filter.mp u.prop).2
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => ?_),hp⟩
    have dvd : (u.val i).natAbs ∣ m := by
      exact (Finset.dvd_prod_of_mem (fun j => (u.val j).natAbs) (Finset.mem_univ i)).trans (dvd_of_eq hp)
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd hm,(Nat.le_of_dvd hm dvd).trans hmX⟩
  let pack (u : A) : (Fin k → Bool) × ↥(factorFiber k X m) :=
    (fun i => decide (0 ≤ u.val i),⟨_,mem u⟩)
  have inj : Function.Injective pack := by
    intro u v h
    apply Subtype.ext
    funext i
    have hc : decide (0 ≤ u.val i) = decide (0 ≤ v.val i) := congrFun (congrArg Prod.fst h) i
    have hlen : (u.val i).natAbs = (v.val i).natAbs :=
      congrFun (congrArg Subtype.val (congrArg Prod.snd h)) i
    by_cases hu : 0 ≤ u.val i <;> by_cases hv : 0 ≤ v.val i <;>
      simp [hu,hv] at hc <;> omega
  simpa [A] using Fintype.card_le_of_injective pack inj

private theorem signed_sum_bound (k P : ℕ) (hP : 0 < P) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ u ∈ signedBox k P, w (absProd u) ≤
      ((k*(2*P)^(k-1):ℕ):ℝ)*w 0 +
      (2:ℝ)^k * ∑ m ∈ Finset.Icc 1 (P^k), ((factorFiber k (P^k) m).card:ℝ)*w m := by
  classical
  let S := signedBox k P
  let X := P^k
  have maps : ∀ u ∈ S, absProd u ∈ Finset.Icc 0 X := by
    intro u hu
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.zero_le _,?_⟩
    calc
      _ ≤ ∏ _i : Fin k, P := by
        apply Finset.prod_le_prod'
        intro i _
        have hi := Finset.mem_Ioo.mp (Fintype.mem_piFinset.mp hu i)
        omega
      _ = _ := by simp [X]
  let count (m : ℕ) := (S.filter (fun u => absProd u = m)).card
  have heq : ∑ u ∈ S, w (absProd u) = ∑ m ∈ Finset.Icc 0 X, (count m:ℝ)* w m := by
    rw [← Finset.sum_fiberwise_of_maps_to maps (fun u => w (absProd u))]
    apply Finset.sum_congr rfl
    intro m _
    trans ∑ _u ∈ S.filter (fun u => absProd u=m), w m
    · apply Finset.sum_congr rfl
      intro u hu
      rw [(Finset.mem_filter.mp hu).2]
    · simp [count]
  have hI : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by ext m; simp; omega
  rw [heq, hI, Finset.sum_insert (by simp), Finset.mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (hw 0)
    exact_mod_cast zeroShift_count k P hP
  · apply Finset.sum_le_sum
    intro m hm
    have hmem := Finset.mem_Icc.mp hm
    have bound := signed_fiber_count k P X m hmem.1 hmem.2
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw m)
    exact_mod_cast bound

private theorem geometricCap_neg (P : ℕ) (θ : AddCircle (1:ℝ)) (m : ℤ) :
    geometricCap P θ (-m) = geometricCap P θ m := by
  rw [geometricCap,geometricCap,fourier_neg]
  have h (z : ℂ) : ‖(starRingEnd ℂ) z - 1‖ = ‖z-1‖ := by
    simpa only [map_sub,map_one] using RCLike.norm_conj (z-1)
  rw [h]
  have hc (z : ℂ) : (starRingEnd ℂ) z = 1 ↔ z=1 := by
    constructor
    · intro he
      simpa using congrArg (starRingEnd ℂ) he
    · rintro rfl
      exact map_one _
  by_cases hz : fourier m θ = 1
  · rw [if_pos ((hc _).mpr hz), if_pos hz]
  · rw [if_neg (fun he => hz ((hc _).mp he)), if_neg hz]

theorem spacingCap_nonneg (P : ℕ) (x : ℝ) : 0 ≤ spacingCap P x := by
  have hd : 0 ≤ nearestDist x := abs_nonneg _
  unfold spacingCap
  split_ifs <;> positivity

theorem spacingCap_le_cap (P : ℕ) (x : ℝ) : spacingCap P x ≤ P := by
  unfold spacingCap
  split_ifs
  · rfl
  · apply min_le_left

/-- The actual Weyl sum bound after collecting zero and nonzero shifts,
with d₅ and nearest-integer weights on ordinary positive integers. -/
theorem sixth_power_weyl_grouped (P : ℕ) (hP : 0 < P) (α : ℝ) (a b : ℤ)
    (hlen : (b-a).toNat ≤ P) :
    ‖∑ x ∈ Finset.Ico a b, fourier (x^6) (α : AddCircle (1:ℝ))‖^32 ≤
      (2*(P:ℝ))^26 * (5*(2*(P:ℝ))^4*P +
        32*∑ m ∈ Finset.Icc 1 (P^5), ((factorFiber 5 (P^5) m).card:ℝ) *
          spacingCap P ((720*m:ℕ)*α)) := by
  apply (sixth_power_weyl P (α : AddCircle (1:ℝ)) a b hlen).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let w := fun m : ℕ => spacingCap P ((720*m:ℕ)*α)
  let S := signedBox 5 P
  have sum_bound := signed_sum_bound 5 P hP w (fun m => spacingCap_nonneg _ _)
  have w0 : w 0 = P := by simp [w,spacingCap,nearestDist]
  rw [shiftSum_prod_eq 5 _ (fun z => geometricCap P (α:AddCircle (1:ℝ)) (720*z))]
  calc
    _ ≤ ∑ u ∈ S, w (absProd u) := by
      apply Finset.sum_le_sum
      intro u _
      let z := ∏ i, u i
      have hz : z.natAbs = absProd u := map_prod Int.natAbsHom u Finset.univ
      have hnat : (absProd u:ℤ) = |z| := by rw [← hz,Int.natCast_natAbs]
      have hg : geometricCap P (α:AddCircle (1:ℝ)) (720*z) =
          geometricCap P (α:AddCircle (1:ℝ)) (720*(absProd u:ℤ)) := by
        rw [hnat]
        rcases le_or_gt 0 z with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, mul_neg, geometricCap_neg]
      apply hg.trans_le
      simpa only [w,Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using
        geometricCap_le_spacingCap P α (720*(absProd u:ℤ))
    _ ≤ _ := by
      rw [w0] at sum_bound
      norm_num [w] at sum_bound ⊢
      exact sum_bound

/-- Cauchy-Schwarz and the divisor moment remove multiplicities, leaving only
one ordinary spacing sum. -/
theorem weighted_divisor_cauchy (Y P : ℕ) (α : ℝ) :
    (∑ m ∈ Finset.Icc 1 Y, ((factorFiber 5 Y m).card:ℝ) *
       spacingCap P ((720*m:ℕ)*α))^2 ≤
     ((Y:ℝ)*((Y.log2:ℝ)+1)^24) *
       ((P:ℝ)* ∑ z ∈ Finset.Icc 1 (720*Y), spacingCap P (z*α)) := by
  classical
  let s := Finset.Icc 1 Y
  let B (m : ℕ) := spacingCap P ((m:ℝ)*α)
  have elem (m : ℕ) : B m^2 ≤ P*B m := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (spacingCap_le_cap _ _) (spacingCap_nonneg _ _)
  have push : ∑ m ∈ s, B (720*m) ≤ ∑ z ∈ Finset.Icc 1 (720*Y), B z := by
    let g (x:ℕ) := 720*x
    have inj : Set.InjOn g (s:Set ℕ) := by intro x _ y _ h; dsimp [g] at h; omega
    have sub : s.image g ⊆ Finset.Icc 1 (720*Y) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      have := Finset.mem_Icc.mp hx
      apply Finset.mem_Icc.mpr
      dsimp [g]
      omega
    rw [← Finset.sum_image inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => spacingCap_nonneg _ _)
  have bd : ∑ m ∈ s, ((factorFiber 5 Y m).card:ℝ)^2 ≤ (Y:ℝ)*((Y.log2:ℝ)+1)^24 := by
    exact_mod_cast fifth_divisor_second_moment Y
  have be : ∑ m ∈ s, B (720*m)^2 ≤ P * ∑ z ∈ Finset.Icc 1 (720*Y), B z := calc
    _ ≤ ∑ m ∈ s, (P:ℝ)*B (720*m) := Finset.sum_le_sum fun m _ => elem _
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left push (by positivity)
  exact (Finset.sum_mul_sq_le_sq_mul_sq s (fun m => ((factorFiber 5 Y m).card:ℝ))
    (fun m => B (720*m))).trans (mul_le_mul bd be (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end

section

private noncomputable def spacingResidual (α : ℝ) (m : ℕ) : ℝ :=
  m*α - (round (m*α) : ℤ)

private noncomputable def slot (q : ℕ) (α : ℝ) (m : ℕ) : ℕ :=
  ⌊2*(q:ℝ)*|spacingResidual α m|⌋₊

private theorem block_gap {q m n : ℕ} (hq : 0 < q) (hb : (2*m)/q = (2*n)/q) :
    |(m:ℝ)-n| < (q:ℝ)/2 := by
  have hm := Nat.mod_add_div (2*m) q
  have hn := Nat.mod_add_div (2*n) q
  have hm' := Nat.mod_lt (2*m) hq
  have hn' := Nat.mod_lt (2*n) hq
  rw [hb] at hm
  have h1 : (2:ℤ)*m < 2*n+q := by omega
  have h2 : (2:ℤ)*n < 2*m+q := by omega
  have r1 : (2:ℝ)*m < 2*n+q := by exact_mod_cast h1
  have r2 : (2:ℝ)*n < 2*m+q := by exact_mod_cast h2
  rw [abs_lt]
  constructor <;> linarith

private theorem slot_gap {q m n : ℕ} (α : ℝ) (hq : 0<q)
    (hs : (0 ≤ spacingResidual α m) ↔ 0 ≤ spacingResidual α n)
    (hc : slot q α m = slot q α n) :
    (q:ℝ)*|spacingResidual α m - spacingResidual α n| < 1/2 := by
  have qm := Nat.floor_le (show 0 ≤ 2*(q:ℝ)*|spacingResidual α m| by positivity)
  have qn := Nat.floor_le (show 0 ≤ 2*(q:ℝ)*|spacingResidual α n| by positivity)
  have m1 := Nat.lt_floor_add_one (2*(q:ℝ)*|spacingResidual α m|)
  have n1 := Nat.lt_floor_add_one (2*(q:ℝ)*|spacingResidual α n|)
  change (slot q α m:ℝ) ≤ _ at qm
  change (slot q α n:ℝ) ≤ _ at qn
  change _ < (slot q α m:ℝ)+1 at m1
  change _ < (slot q α n:ℝ)+1 at n1
  rw [hc] at qm m1
  have eq : |spacingResidual α m - spacingResidual α n| = abs (|spacingResidual α m| - |spacingResidual α n|) := by
    by_cases h : 0 ≤ spacingResidual α m
    · rw [abs_of_nonneg h,abs_of_nonneg (hs.mp h)]
    · rw [abs_of_neg (lt_of_not_ge h),abs_of_neg (lt_of_not_ge (mt hs.mpr h)),neg_sub_neg,abs_sub_comm]
  rw [eq, ← abs_of_nonneg (show 0 ≤ (q:ℝ) by positivity), ← abs_mul, abs_lt, mul_sub]
  constructor <;> linarith

/-- A short block, a sign of the signed nearest-integer error, and a subinterval
index distinguish every summation index when α is approximated by a/q. -/
private theorem phase_tag_injective {a : ℤ} {q : ℕ} {α : ℝ} (hq : 0<q)
    (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ)) {m n : ℕ}
    (hb : (2*m)/q = (2*n)/q) (hs : (0 ≤ spacingResidual α m) ↔ 0 ≤ spacingResidual α n)
    (hc : slot q α m = slot q α n) : m=n := by
  let d : ℤ := (m:ℤ)-n
  let k : ℤ := round (m*α) - round (n*α)
  let z : ℤ := a*d-q*k
  have qr : (0:ℝ) < q := by exact_mod_cast hq
  have db : |(d:ℝ)| < q/2 := by simpa [d] using block_gap hq hb
  have small : |(z:ℝ)| < 1 := calc
    _ = |(q:ℝ)*(spacingResidual α m - spacingResidual α n) - (q*α-a)*d| := by
      congr 1
      dsimp [z,d,k,spacingResidual]
      push_cast
      ring
    _ ≤ |(q:ℝ)*(spacingResidual α m - spacingResidual α n)| + |(q*α-a)*d| := abs_sub _ _
    _ < 1 := by
      rw [abs_mul,abs_mul,abs_of_pos qr]
      have h1 := slot_gap α hq hs hc
      have h2 := mul_le_mul_of_nonneg_right approx (abs_nonneg (d:ℝ))
      have h3 : 1/(q:ℝ)*|(d:ℝ)| < 1/2 := by
        rw [one_div,inv_mul_eq_div,(div_lt_iff₀ qr)]
        linarith
      linarith
  have z0 : z=0 := by
    have hz : |z| < 1 := by exact_mod_cast small
    rw [abs_lt] at hz
    omega
  have vz : (q:ℤ) ∣ a*d := ⟨k,sub_eq_zero.mp z0⟩
  have hdvd := cop.dvd_of_dvd_mul_left vz
  have absd : d.natAbs < (q:ℤ).natAbs := by
    have h1 : |d| < (q:ℤ) := by exact_mod_cast (show |(d:ℝ)| < q by linarith)
    simpa only [Int.natAbs_natCast, ← Int.natCast_natAbs, Nat.cast_lt] using h1
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd absd
  dsimp [d] at this
  omega

/-- Explicit spacing bound for the ordinary unweighted sum of truncations.
The integer q need only be positive. -/
theorem rational_spacing (P X q : ℕ) (a : ℤ) (α : ℝ) (hq : 0 < q)
    (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ)) :
    ∑ m ∈ Finset.Icc 1 X, spacingCap P (m*α) ≤
      4*((X:ℝ)/q+1)*(P+q*(1+Real.log q)) := by
  classical
  let S := Finset.Icc 1 X
  let blocks := (2*X)/q+1
  let T := Finset.range blocks ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.Icc 0 q)
  let tag (m:ℕ) : ℕ × Bool × ℕ :=
    ((2*m)/q,decide (0 ≤ spacingResidual α m),slot q α m)
  let W (j : ℕ) : ℝ := if j=0 then P else (q:ℝ)/j
  have qr : (0:ℝ) < q := by exact_mod_cast hq
  have nw (j : ℕ) : 0 ≤ W j := by dsimp [W]; split_ifs <;> positivity
  have maps : ∀ m ∈ S, tag m ∈ T := by
    intro m hm
    have hmx := (Finset.mem_Icc.mp hm).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),?_⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ⟨Nat.zero_le _,?_⟩⟩
    have sm : |spacingResidual α m| ≤ 1/2 := abs_sub_round _
    have bound : 2*(q:ℝ)*|spacingResidual α m| ≤ q := by
      nlinarith [mul_le_mul_of_nonneg_left sm qr.le]
    simpa [slot,tag] using Nat.floor_mono bound
  have inj : Set.InjOn tag (S : Set ℕ) := by
    intro m _ n _ h
    apply phase_tag_injective hq cop approx (congrArg Prod.fst h) _ (congrArg (fun p => p.2.2) h)
    have hc : decide (0 ≤ spacingResidual α m) = decide (0 ≤ spacingResidual α n) := congrArg (fun p => p.2.1) h
    by_cases hm : 0 ≤ spacingResidual α m <;> by_cases hn : 0 ≤ spacingResidual α n <;> simp_all only [decide_true,decide_false,iff_self,Bool.false_eq_true,Bool.true_eq_false]
  have term (m:ℕ) : spacingCap P (m*α) ≤ W (slot q α m) := by
    have hdnn : 0 ≤ nearestDist (m*α) := abs_nonneg _
    have flo := Nat.floor_le (show 0 ≤ 2*(q:ℝ)*|spacingResidual α m| by positivity)
    change (slot q α m:ℝ) ≤ 2*(q:ℝ)*nearestDist (m*α) at flo
    by_cases h0 : slot q α m = 0
    · simp only [W,h0,if_true,spacingCap]
      split_ifs <;> first | exact le_rfl | exact min_le_left _ _
    · have hslot : (0:ℝ)<slot q α m := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hd : 0 < nearestDist (m*α) := by
        by_contra! h
        have := le_antisymm h hdnn
        rw [this, mul_zero] at flo
        linarith
      simp only [W,h0,if_false,spacingCap,hd.ne']
      apply (min_le_right _ _).trans
      apply (div_le_div_iff₀ (by positivity) hslot).mpr
      linarith
  have cells : ∑ j ∈ Finset.Icc 0 q, W j ≤ P+q*(1+Real.log q) := by
    have hI : Finset.Icc 0 q = insert 0 (Finset.Icc 1 q) := by ext i; simp; omega
    rw [hI,Finset.sum_insert (by simp)]
    change (if (0:ℕ)=0 then (P:ℝ) else _) + _ ≤ _
    simp only [if_true,add_le_add_iff_left]
    have frac : ∑ j ∈ Finset.Icc 1 q, W j = (q:ℝ) * (harmonic q:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjp := (Finset.mem_Icc.mp hj).1
      simp [W,show j ≠ 0 by omega,div_eq_mul_inv]
    rw [frac]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) qr.le
  have count : (blocks:ℝ) ≤ 2*(X:ℝ)/q+1 := by
    have h := Nat.div_mul_le_self (2*X) q
    have hn : ((2*X/q:ℕ):ℝ) * ↑q ≤ 2*(X:ℝ) := by exact_mod_cast h
    simpa [blocks] using add_le_add_right ((le_div_iff₀ qr).mpr hn) 1
  have non : 0 ≤ (P:ℝ)+q*(1+Real.log q) := by
    have hlog := Real.log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast hq)
    positivity
  calc
    _ ≤ ∑ m ∈ S, W (tag m).2.2 := Finset.sum_le_sum fun m _ => term m
    _ = ∑ t ∈ S.image tag, W t.2.2 := (Finset.sum_image (f := fun t : ℕ × Bool × ℕ => W t.2.2) inj).symm
    _ ≤ ∑ t ∈ T, W t.2.2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr maps) (fun t _ _ => nw _)
    _ = (blocks:ℝ)*2*∑ j ∈ Finset.Icc 0 q, W j := by
      simp [T,Finset.sum_product, mul_assoc,two_mul]
      ring
    _ ≤ _ := by
      apply mul_le_mul _ cells (Finset.sum_nonneg fun _ _ => nw _) (by positivity)
      rw [mul_div_assoc] at count
      linarith

end

section

private theorem minor_margins (e : ℕ) (he : 1600 ≤ e) :
    8*(e+1)+10 ≤ 2^(e/120+1) ∧
    2^16*(2^(e/120+1))^25*(2^(3*e/10+34))^2 ≤ 2^(19*e/20) ∧
    2^(3*e/10+34) ≤ 2^e := by
  have hk : 13 ≤ e/120 := by omega
  have hpow : e/120-13+1 ≤ 2^(e/120-13) := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have base : 2^(e/120+1) = 16384 * 2^(e/120-13) := by
    rw [show e/120+1 = 14+(e/120-13) by omega, pow_add]
    norm_num
  refine ⟨by omega,?_,?_⟩
  · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem approx_algebra (p q K A : ℝ) (hp : 1 ≤ p) (hA : 1 ≤ A) (hK : 0<K)
    (hkq : K≤q) (hkp : K≤p) (hbig : q*K≤2*p^6) :
    4*(720*p^5/q+1)*(p+q*A)*K ≤ 65536*p^6*A := by
  have qpos := lt_of_lt_of_le hK hkq
  have pp : p ≤ p^6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1 ≤ 6)
  have kq : K/q ≤ 1 := (div_le_one qpos).mpr hkq
  have c1 : 720*p^6*(K/q) ≤ 720*p^6*A := by gcongr; exact kq.trans hA
  have c2 : 720*p^5*A*K ≤ 720*p^6*A := calc
    _ ≤ 720*p^5*A*p := by gcongr
    _ = _ := by ring
  have c3 : p*K ≤ p^6*A := calc
    _ ≤ p*p := by gcongr
    _ = p^2 := by ring
    _ ≤ p^6 := pow_le_pow_right₀ hp (by decide)
    _ ≤ p^6*A := le_mul_of_one_le_right (by positivity) hA
  have c4 : q*A*K ≤ 2*p^6*A := by
    rw [mul_right_comm]; gcongr
  have eq : 4*(720*p^5/q+1)*(p+q*A)*K =
      4*(720*p^6*(K/q) + 720*p^5*A*K + p*K + q*A*K) := by
    field_simp
    ring
  rw [eq]
  nlinarith [show 0 ≤ p^6*A by positivity]

private theorem divisor_weight_small (p A B K D : ℝ) (hp : 1 ≤ p) (_hA : 1 ≤ A)
    (hB : 0 < B) (hK : 0 < K) (hD : 0 ≤ D)
    (budget : 65536*A^25*B^2 ≤ K)
    (bound : D^2*K ≤ 65536*p^12*A^25) : D*B ≤ p^6 := by
  have h1 := mul_le_mul_of_nonneg_right bound (sq_nonneg B)
  have h2 := mul_le_mul_of_nonneg_left budget (by positivity : 0 ≤ p^12)
  have h3 : (D*B)^2 * K ≤ (p^6)^2 * K := by nlinarith only [h1,h2]
  have h4 := (mul_le_mul_iff_left₀ hK).mp h3
  exact (sq_le_sq₀ (mul_nonneg hD hB.le) (by positivity)).mp h4

private theorem enlarge_spacing (t c p q l A : ℝ) (h : t ≤ c*(p+q*l))
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hl : l ≤ A) : t ≤ c*(p+q*A) :=
  h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hl hq) p) hc)


private theorem spacing_normalize (P q K A : ℕ) (a : ℤ) (α : ℝ)
    (qpos : 0<q) (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ))
    (hP : (1:ℝ)≤P) (hA : (1:ℝ)≤A) (hK : (0:ℝ)<K)
    (hkq' : (K:ℝ)≤q) (hkp' : (K:ℝ)≤P) (hqhi' : (q:ℝ)*K ≤ 2*(P:ℝ)^6)
    (hlog : 1+Real.log q ≤ (A:ℝ)) :
    (∑ z ∈ Finset.Icc 1 (720*P^5 : ℕ), spacingCap P ((z:ℝ)*α)) * K ≤ 65536*(P:ℝ)^6*A := by
  have castX : ((720*P^5:ℕ):ℝ) = 720*(P:ℝ)^5 := by push_cast; ring
  have ht := rational_spacing P (720*P^5) q a α qpos cop approx
  rw [castX] at ht
  have nonc : (0:ℝ) ≤ 4*(720*(P:ℝ)^5/q+1) := by positivity
  have hnext := enlarge_spacing _ (4*(720*(P:ℝ)^5/q+1)) P q (1+Real.log q) A
    ht nonc (Nat.cast_nonneg _) hlog
  exact (mul_le_mul_of_nonneg_right hnext hK.le).trans
    (approx_algebra P q K A hP hA hK hkq' hkp' hqhi')

private theorem combine_cauchy (p A t k d L : ℝ) (hp : 0≤p) (_hA : 0≤A) (ht : 0≤t)
    (hk : 0≤k) (hl : 0≤L) (hla : L≤A) (bound : d^2 ≤ p^5*L^24*(p*t))
    (ts : t*k ≤ 65536*p^6*A) : d^2*k ≤ 65536*p^12*A^25 := calc
  _ ≤ (p^5*L^24*(p*t))*k := mul_le_mul_of_nonneg_right bound hk
  _ ≤ (p^5*A^24*(p*t))*k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hla 24) (by positivity))
    (mul_nonneg hp ht)) hk
  _ = p^6*A^24*(t*k) := by ring
  _ ≤ p^6*A^24*(65536*p^6*A) := mul_le_mul_of_nonneg_left ts (by positivity)
  _ = _ := by ring

set_option maxRecDepth 10000 in
private theorem finish_point (p b t d F : ℝ) (hp : 0≤p) (hb : 0≤b) (hbscale : b=t*2^34)
    (hbp : b≤p) (dB : d*b ≤ p^6) (f : F ≤ (2*p)^26*(5*(2*p)^4*p+32*d)) :
    F*t ≤ p^32 := by
  have hFB := mul_le_mul_of_nonneg_right f hb
  have h1 := mul_le_mul_of_nonneg_left hbp (pow_nonneg hp 31)
  have h2 := mul_le_mul_of_nonneg_left dB (pow_nonneg hp 26)
  calc
    _ = (F*b)/2^34 := by rw [hbscale]; ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (hFB.trans (by
      nlinarith only [h1,h2,pow_nonneg hp 32]))

set_option maxHeartbeats 2500000 in
/-- Dyadic form of the pointwise minor-arc saving. K is chosen below the
Dirichlet major-arc cutoff, with room for simple integer floor estimates. -/
theorem minor_weyl_pointwise (P q : ℕ) (a : ℤ) (α : ℝ) (lo hi : ℤ)
    (hlarge : 1600 ≤ P.log2) (hlen : (hi-lo).toNat ≤ P)
    (cop : IsCoprime (q:ℤ) a) (approx : |q*α-a| ≤ 1/(q:ℝ))
    (qlo : 2^(19*P.log2/20) ≤ q) (qhi : q*2^(19*P.log2/20) ≤ 2*P^6) :
    ‖∑ x ∈ Finset.Ico lo hi, fourier (x^6) (α : AddCircle (1:ℝ))‖^32 *
      (2:ℝ)^(3*P.log2/10) ≤ (P:ℝ)^32 := by
  let e := P.log2
  let A : ℕ := 2^(e/120+1)
  let B : ℕ := 2^(3*e/10+34)
  let K : ℕ := 2^(19*e/20)
  have he : 1600 ≤ e := hlarge
  have pp : 0<P := by
    by_contra! hp
    have pz : P=0 := by omega
    rw [pz] at hlarge
    exact (by decide : ¬ 1600 ≤ Nat.log2 0) hlarge
  have eLo : 2^e ≤ P := (Nat.le_log2 pp.ne').mp le_rfl
  have eHi : P < 2^(e+1) := (Nat.log2_lt pp.ne').mp (Nat.lt_succ_self _)
  have kpos : 0<K := pow_pos (by decide) _
  have apos : 0<A := pow_pos (by decide) _
  have bpos : 0<B := pow_pos (by decide) _
  have hkq : K≤q := qlo
  have hkp : K≤P := (Nat.pow_le_pow_right (by decide : 0<2) (show 19*e/20 ≤ e by omega)).trans eLo
  have qpos := kpos.trans_le hkq
  obtain ⟨size,budget,hbe⟩ := minor_margins e he
  have hbp : B≤P := hbe.trans eLo
  have bd : (P^5).log2+1 ≤ A := by
    have hhi : P^5 < 2^((e+1)*5) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left eHi (by decide)
    have hlog := (Nat.log2_lt (pow_ne_zero 5 pp.ne')).mpr hhi
    dsimp [A]; omega
  have qbound : q ≤ 2*P^6 := by
    have hh : q ≤ q*K := Nat.le_mul_of_pos_right q kpos
    exact hh.trans qhi
  have qbin : q ≤ 2^(6*(e+1)+1) := calc
    _ ≤ 2*P^6 := qbound
    _ ≤ 2*(2^(e+1))^6 := by gcongr
    _ = _ := by rw [← pow_mul,pow_succ, Nat.mul_comm (e+1) 6, Nat.mul_comm]
  have hlog : 1+Real.log q ≤ (A:ℝ) := by
    have qb : (q:ℝ) ≤ (2:ℝ)^(6*(e+1)+1) := by exact_mod_cast qbin
    have h := Real.log_le_log (by exact_mod_cast qpos) qb
    rw [Real.log_pow] at h
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hs : 6*(e+1)+2 ≤ A := by dsimp [A]; omega
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ)≤((6*(e+1)+1:ℕ):ℝ))
    exact le_trans (by exact_mod_cast (show (1:ℝ)+Real.log q ≤ ((6*(e+1)+2:ℕ):ℝ) by
      push_cast at h hmul ⊢; linarith)) (by exact_mod_cast hs)
  let D : ℝ := ∑ m ∈ Finset.Icc 1 (P^5), ((factorFiber 5 (P^5) m).card:ℝ) *
        spacingCap P ((720*m:ℕ)*α)
  let T : ℝ := ∑ z ∈ Finset.Icc 1 (720*P^5 : ℕ), spacingCap P ((z:ℝ)*α)
  have dpos : 0≤D := by
    dsimp only [D]
    apply Finset.sum_nonneg
    intro m _
    exact mul_nonneg (Nat.cast_nonneg _) (spacingCap_nonneg _ _)
  have tpos : 0≤T := by
    dsimp only [T]
    apply Finset.sum_nonneg
    intro z _
    exact spacingCap_nonneg _ _
  have hK : (0:ℝ)<K := by exact_mod_cast kpos
  have hP : (1:ℝ)≤P := by exact_mod_cast pp
  have hA : (1:ℝ)≤A := by exact_mod_cast apos
  have hkq' : (K:ℝ)≤q := by exact_mod_cast hkq
  have hkp' : (K:ℝ)≤P := by exact_mod_cast hkp
  have hqhi' : (q:ℝ)*K ≤ 2*(P:ℝ)^6 := by exact_mod_cast qhi
  have ts : T * K ≤ 65536*(P:ℝ)^6*A :=
    spacing_normalize P q K A a α qpos cop approx hP hA hK hkq' hkp' hqhi' hlog
  have ds : D^2*K ≤ 65536*(P:ℝ)^12*A^25 := by
    have h := weighted_divisor_cauchy (P^5) P α
    change D^2 ≤ ((P^5:ℕ):ℝ)*(((P^5).log2:ℝ)+1)^24*((P:ℝ)*T) at h
    push_cast at h
    have hbl : ((P^5).log2:ℝ)+1 ≤ A := by exact_mod_cast bd
    exact combine_cauchy P A T K D (((P^5).log2:ℝ)+1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      tpos hK.le (add_nonneg (Nat.cast_nonneg _) zero_le_one) hbl h ts
  have hbu : 65536*(A:ℝ)^25*(B:ℝ)^2 ≤ K := by exact_mod_cast budget
  have dB := divisor_weight_small P A B K D hP hA (Nat.cast_pos.mpr bpos) hK dpos hbu ds
  have f := sixth_power_weyl_grouped P pp α lo hi hlen
  change _ ≤ (2*(P:ℝ))^26*(5*(2*(P:ℝ))^4*P+32*D) at f
  have hbp' : (B:ℝ) ≤ P := Nat.cast_le.mpr hbp
  have bscale : (B:ℝ) = (2:ℝ)^(3*e/10)*2^34 := by
    change ((2^(3*e/10+34):ℕ):ℝ) = _
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
  exact finish_point P B ((2:ℝ)^(3*e/10)) D _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    bscale hbp' dB f

end

/-- The positive-base sixth-power sum has a power saving at each deep minor
frequency. The denominator and approximation error use Dirichlet's scale. -/
theorem broad_minor_rational (P q : ℕ) (a : ℤ) (α : ℝ)
    (hP : 1600 ≤ P.log2) (cop : IsCoprime (q:ℤ) a)
    (approx : |q*α-a| ≤ 1/(q:ℝ))
    (lo : 2^(19*P.log2/20) ≤ q) (hi : q*2^(19*P.log2/20) ≤ 2*P^6) :
    ‖broadSum P (α : Circle)‖^32 * (2:ℝ)^(3*P.log2/10) ≤ (P:ℝ)^32 := by
  have eq : broadSum P (α : Circle) =
      ∑ x ∈ Finset.Ico (1:ℤ) ((P:ℤ)+1), fourier (x^6) (α : Circle) := by
    unfold broadSum
    apply Finset.sum_nbij' (fun x : ℕ => (x:ℤ)) Int.toNat
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      simp only [Finset.mem_Ico]
      omega
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      simp only [Finset.mem_Icc]
      omega
    · intro x _
      simp
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      omega
    · intro _ _
      rfl
  rw [eq]
  exact minor_weyl_pointwise P q a α 1 (P+1) hP (by omega) cop approx lo hi

set_option maxRecDepth 5000 in
/-- Convert the explicit dyadic saving into a real power for every admissible P. -/
theorem power_saving (P : ℕ) (F : ℝ) (hF : 0 ≤ F) (hP : 1600 ≤ P.log2)
    (bound : F^32 * (2:ℝ)^(3*P.log2/10) ≤ (P:ℝ)^32) :
    F ≤ (P:ℝ)^(991/1000:ℝ) := by
  let e := P.log2
  let k := 3*e/10
  have pp : 0 < P := by
    by_contra! h
    have hz : P = 0 := by omega
    simp [hz] at hP
  have pr : 0 < (P:ℝ) := by exact_mod_cast pp
  have eHi : (P:ℝ) ≤ (2:ℝ)^(e+1) := by
    exact_mod_cast ((Nat.log2_lt pp.ne').mp (Nat.lt_succ_self e)).le
  have idx : (e+1)*36 ≤ k*125 := by dsimp [e,k]; omega
  have gain : (P:ℝ)^36 ≤ ((2:ℝ)^k)^125 := calc
    _ ≤ ((2:ℝ)^(e+1))^36 := pow_le_pow_left₀ pr.le eHi _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) idx
  have prod : (F^32)^125 * ((2:ℝ)^k)^125 ≤ ((P:ℝ)^32)^125 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) bound _
  have unscaled : F^4000 * (P:ℝ)^36 ≤ (P:ℝ)^3964 * (P:ℝ)^36 := calc
    _ = (F^32)^125*(P:ℝ)^36 := by rw [← pow_mul]
    _ ≤ (F^32)^125*((2:ℝ)^k)^125 := mul_le_mul_of_nonneg_left gain (pow_nonneg (pow_nonneg hF 32) 125)
    _ ≤ _ := prod
    _ = _ := by rw [← pow_mul, ← pow_add]
  have raw := (mul_le_mul_iff_left₀ (pow_pos pr 36)).mp unscaled
  apply (pow_le_pow_iff_left₀ hF (Real.rpow_nonneg pr.le _) (by decide : 4000 ≠ 0)).mp
  have ex : (991/1000:ℝ) * (4000:ℕ) = (3964:ℕ) := by norm_num
  rw [← Real.rpow_mul_natCast pr.le, ex, Real.rpow_natCast]
  exact raw

/-- The large-denominator portion of the minor arcs for the exact floor
sixth root of N, from the lower endpoint of the official analytic subgoal. -/
theorem deep_minor_bound (N : ℕ) (α : ℝ) (hN : 2^10000 ≤ N)
    (outside : let P := Nat.nthRoot 6 N
               let K := 2^(19*P.log2/20)
               ∀ r : ℚ, r.den < K → K/(P:ℝ)^6 < |r.den*α-r.num|) :
    ‖broadSum (Nat.nthRoot 6 N) (α : Circle)‖ ≤ (N:ℝ)^(991/6000:ℝ) := by
  let P := Nat.nthRoot 6 N
  let K := 2^(19*P.log2/20)
  have size : 2^1600 ≤ P := by
    apply (Nat.le_nthRoot_iff (by decide : 6 ≠ 0)).mpr
    apply le_trans _ hN
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have pp : 0 < P := (pow_pos (by decide : 0 < 2) 1600).trans_le size
  have large := (Nat.le_log2 pp.ne').mpr size
  have hk : K ≤ P := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 19*P.log2/20 ≤ P.log2 by omega)).trans ((Nat.le_log2 pp.ne').mp le_rfl)
  have hkP : K ≤ P^6 := hk.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right pp (by decide : 1 ≤ 6))
  obtain ⟨r, lo, hi, cop, approx⟩ := minor_dirichlet P K α (pow_pos (by decide) _) hkP outside
  have h := broad_minor_rational P r.den r.num α large cop approx lo hi
  have F := power_saving P _ (norm_nonneg _) large h
  have nn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have root : (P:ℝ) ≤ (N:ℝ)^(1/6:ℝ) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg nn _) (by decide : 6 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast nn]
    norm_num
    exact_mod_cast (Nat.pow_nthRoot_le (a:=N) (n:=6) (Or.inl (by decide)))
  calc
    _ ≤ _ := F
    _ ≤ ((N:ℝ)^(1/6:ℝ))^(991/1000:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) root (by norm_num)
    _ = _ := by rw [← Real.rpow_mul nn]; norm_num

end Weyl

section IntermediateArcs

open MeasureTheory AddCircle

theorem broadIntegral_le_one (t : ℝ) : ‖broadIntegral t‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=sixthPhase (2*Real.pi*t)) (C:=1) (fun x _ => (Complex.norm_exp_I_mul_ofReal _).le)
  simpa only [broadIntegral, sub_zero, abs_one, mul_one, one_mul] using h

private theorem intermediate_budget (p : ℝ) (hbig : (2:ℝ)^1600 ≤ p) :
    32*p^(19/20:ℝ)+8192*p^(35/36:ℝ) ≤ p^(991/1000:ℝ) := by
  have hp : 1 ≤ p := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hbig
  have low : (16384:ℝ) ≤ p^(1/100:ℝ) := calc
    _ ≤ ((2:ℝ)^1600)^(1/100:ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hbig (by norm_num)
  have term (u c : ℝ) (hc : 2*c≤16384) (hu : 1/100+u≤991/1000) :
      2*(c*p^u) ≤ p^(991/1000:ℝ) := calc
    _ = (2*c)*p^u := by ring
    _ ≤ p^(1/100:ℝ)*p^u := mul_le_mul_of_nonneg_right (hc.trans low) (Real.rpow_nonneg (zero_le_one.trans hp) _)
    _ = p^(1/100+u) := (Real.rpow_add (zero_lt_one.trans_le hp) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp hu
  linarith [term (19/20) 32 (by norm_num) (by norm_num),
    term (35/36) 8192 (by norm_num) (by norm_num)]

private theorem model_intermediate_bound (P q a : ℕ) (t : ℝ) (hp : 0<P) (hq : 0<q)
    (hc : a.Coprime q)
    (outside : (P:ℝ)^(1/6:ℝ) ≤ q ∨ (P:ℝ)^(1/6:ℝ) ≤ |t|) :
    ‖completeSixth q (a:ℤ)*broadIntegral t‖ ≤ 8192/(P:ℝ)^(1/36:ℝ) := by
  have pr : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  have nn : 0≤(P:ℝ) := Nat.cast_nonneg _
  have hD : 0 < (P:ℝ)^(1/36:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [norm_mul]
  rcases outside with h | h
  · apply (mul_le_of_le_one_right (norm_nonneg _) (broadIntegral_le_one _)).trans
    apply (le_div_iff₀ hD).mpr
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 6≠0)).mp
    have e : ((P:ℝ)^(1/36:ℝ))^6 = (P:ℝ)^(1/6:ℝ) := by
      rw [← Real.rpow_mul_natCast nn]; norm_num
    rw [mul_pow, e, mul_comm]
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)).trans
      (Arithmetic.complete_envelope q a hq hc)
  · apply (mul_le_of_le_one_left (norm_nonneg _) (completeSixth_norm q (a:ℤ) hq)).trans
    have ht : 1 ≤ |t| := (Real.one_le_rpow pr (by norm_num : (0:ℝ)≤1/6)).trans h
    have decay := sixth_integral_decay t ht
    change ‖broadIntegral t‖ ≤ _ at decay
    rw [Real.rpow_neg (abs_nonneg _), ← one_div] at decay
    apply decay.trans
    have d : (P:ℝ)^(1/36:ℝ) ≤ |t|^((6:ℝ)⁻¹) := calc
      _ = ((P:ℝ)^(1/6:ℝ))^((6:ℝ)⁻¹) := by rw [← Real.rpow_mul nn]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg nn _) h (by norm_num)
    calc
      _ ≤ 2*(1/(P:ℝ)^(1/36:ℝ)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hD d) (by norm_num)
      _ ≤ _ := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hD.le

/-- Between the central rectangles and the large-denominator minor arcs, the
same power saving holds for each allowed rational approximation. -/
theorem intermediate_rational (P q a : ℕ) (t : ℝ) (big : 2^1600 ≤ P)
    (hq : 0<q) (hc : a.Coprime q)
    (qlo : (q:ℝ) ≤ (P:ℝ)^(19/20:ℝ)) (close : (q:ℝ)*|t| ≤ (P:ℝ)^(19/20:ℝ))
    (outside : (P:ℝ)^(1/6:ℝ) ≤ q ∨ (P:ℝ)^(1/6:ℝ) ≤ |t|) :
    ‖broadSum P ((((a:ℝ)/q+t/(P:ℝ)^6:ℝ)):Circle)‖ ≤ (P:ℝ)^(991/1000:ℝ) := by
  let z := broadSum P ((((a:ℝ)/q+t/(P:ℝ)^6:ℝ)):Circle)
  let v := completeSixth q (a:ℤ)*broadIntegral t
  have pp : 0<P := (pow_pos (by decide : 0<2) 1600).trans_le big
  have pr : 0<(P:ℝ) := by exact_mod_cast pp
  have qr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have K1 : 1 ≤ (P:ℝ)^(19/20:ℝ) := Real.one_le_rpow (by exact_mod_cast pp) (by norm_num)
  have err := broad_rational_approx P q (a:ℤ) t hq pp
  push_cast at err
  change ‖z/(P:ℂ)-v‖ ≤ _ at err
  have model := model_intermediate_bound P q a t pp hq hc outside
  have tri := norm_add_le (z/(P:ℂ)-v) v
  rw [sub_add_cancel, norm_div, Complex.norm_natCast] at tri
  have coeff : (2*(q:ℝ)+1)*(2*Real.pi)*|t| ≤ 24*(P:ℝ)^(19/20:ℝ) := calc
    _ ≤ (3*(q:ℝ))*(2*4)*|t| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul (by linarith) (by linarith [Real.pi_lt_four]) (by positivity) (by positivity)
    _ = 24*((q:ℝ)*|t|) := by ring
    _ ≤ _ := by gcongr
  have eb : 2+2*(q:ℝ)+(2*q+1)*(2*Real.pi)*|t| ≤ 32*(P:ℝ)^(19/20:ℝ) := by linarith
  have r : ‖z‖/(P:ℝ) ≤ 32*(P:ℝ)^(19/20:ℝ)/P+8192/(P:ℝ)^(1/36:ℝ) :=
    tri.trans (add_le_add (err.trans (div_le_div_of_nonneg_right eb pr.le)) model)
  have hD : 0 < (P:ℝ)^(1/36:ℝ) := Real.rpow_pos_of_pos pr _
  have ex : (P:ℝ)/(P:ℝ)^(1/36:ℝ) = (P:ℝ)^(35/36:ℝ) := by
    rw [show (35/36:ℝ)=1-1/36 by norm_num, Real.rpow_sub pr, Real.rpow_one]
  calc
    ‖z‖ ≤ _ := (div_le_iff₀ pr).mp r
    _ = 32*(P:ℝ)^(19/20:ℝ)+8192*((P:ℝ)/(P:ℝ)^(1/36:ℝ)) := by field_simp
    _ ≤ _ := by rw [ex]; exact intermediate_budget _ (by exact_mod_cast big)

/-- The central rectangles have denominator and scaled frequency width P^(1/6). -/
def centralArcs (P : ℕ) : Set ℝ :=
  Set.Ioc 0 1 ∩ {α | ∃ q a : ℕ, 0<q ∧ a.Coprime q ∧
    (q:ℝ)<(P:ℝ)^(1/6:ℝ) ∧ |(α-(a:ℝ)/q)*(P:ℝ)^6| < (P:ℝ)^(1/6:ℝ)}

theorem centralArcs_measurable (P : ℕ) : MeasurableSet (centralArcs P) := by
  apply measurableSet_Ioc.inter _
  apply IsOpen.measurableSet
  apply isOpen_iff_forall_mem_open.mpr
  intro α ⟨q,a,hq,hc,hH,ht⟩
  refine ⟨{x : ℝ | |(x-(a:ℝ)/q)*(P:ℝ)^6| < (P:ℝ)^(1/6:ℝ)},
    fun x hx => ⟨q,a,hq,hc,hH,hx⟩, isOpen_lt (by fun_prop) continuous_const, ht⟩

private theorem cutoff_le (P : ℕ) (pp : 0<P) :
    ((2^(19*P.log2/20) : ℕ):ℝ) ≤ (P:ℝ)^(19/20:ℝ) := by
  let e := P.log2
  have step := Nat.div_mul_le_self (19*e) 20
  have cast : (↑(19*e/20:ℕ):ℝ)*20 ≤ 19*(e:ℝ) := by exact_mod_cast step
  have lo : (2:ℝ)^e ≤ P := by exact_mod_cast ((Nat.le_log2 pp.ne').mp (le_refl e))
  push_cast
  calc
    (2:ℝ)^(19*e/20) = (2:ℝ)^((19*e/20:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2:ℝ)^((e:ℝ)*(19/20)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ((2:ℝ)^e)^(19/20:ℝ) := Real.rpow_natCast_mul (by norm_num) _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) lo (by norm_num)

/-- Uniform pointwise cancellation on the entire complement of the central rectangles. -/
theorem complement_bound (P : ℕ) (α : ℝ) (big : 2^1600 ≤ P) (hα : α ∈ Set.Ioc 0 1)
    (outside : α ∉ centralArcs P) :
    ‖broadSum P (α:Circle)‖ ≤ (P:ℝ)^(991/1000:ℝ) := by
  let K := 2^(19*P.log2/20)
  have pp : 0<P := (pow_pos (by decide : 0<2) 1600).trans_le big
  have pr : 0<(P:ℝ) := by exact_mod_cast pp
  have Kpos : 0<K := pow_pos (by decide) _
  have hk : K ≤ P := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 19*P.log2/20 ≤ P.log2 by omega)).trans ((Nat.le_log2 pp.ne').mp le_rfl)
  have hkP : K ≤ P^6 := hk.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right pp (by decide : 1 ≤ 6))
  by_cases deep : ∀ r : ℚ, r.den < K → K/(P:ℝ)^6 < |r.den*α-r.num|
  · obtain ⟨r,lo,hi,cop,approx⟩ := Weyl.minor_dirichlet P K α Kpos hkP deep
    have L := (Nat.le_log2 pp.ne').mpr big
    exact Weyl.power_saving P _ (norm_nonneg _) L
      (Weyl.broad_minor_rational P r.den r.num α L cop approx lo hi)
  push Not at deep
  obtain ⟨r, den, dist⟩ := deep
  let q := r.den
  let a := r.num.toNat
  have qp : 0<q := r.pos
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have unit : |(q:ℝ)*α-r.num| ≤ 1 := dist.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hkP))
  have natural : 0≤r.num := by
    by_contra! ne
    have z : (r.num:ℝ) ≤ -1 := by exact_mod_cast (show r.num ≤ -1 by omega)
    linarith [(abs_le.mp unit).2, mul_pos qr hα.1]
  have ha : (a:ℤ) = r.num := Int.toNat_of_nonneg natural
  have ar : (a:ℝ) = r.num := by exact_mod_cast ha
  have cop := r.reduced
  rw [← ha, Int.natAbs_natCast] at cop
  let t := (α-(a:ℝ)/q)*(P:ℝ)^6
  have qt : (q:ℝ)*t = ((q:ℝ)*α-r.num)*(P:ℝ)^6 := by dsimp only [t]; rw [ar]; field_simp
  have qt' : (q:ℝ)*|t| = |(q:ℝ)*α-r.num| * (P:ℝ)^6 := calc
    _ = |(q:ℝ)*t| := by rw [abs_mul (q:ℝ) t, abs_of_pos qr]
    _ = |((q:ℝ)*α-r.num)*(P:ℝ)^6| := congrArg abs qt
    _ = _ := by rw [abs_mul, abs_of_pos (pow_pos pr 6)]
  have scaled : (q:ℝ)*|t| ≤ K := qt'.trans_le ((le_div_iff₀ (pow_pos pr 6)).mp dist)
  have small : (q:ℝ) ≤ K := by exact_mod_cast den.le
  have Kbound : (K:ℝ) ≤ (P:ℝ)^(19/20:ℝ) := cutoff_le P pp
  have distant : (P:ℝ)^(1/6:ℝ) ≤ q ∨ (P:ℝ)^(1/6:ℝ) ≤ |t| := by
    by_contra! near
    exact outside ⟨hα,q,a,qp,cop,near.1,near.2⟩
  have h := intermediate_rational P q a t big qp cop (small.trans Kbound) (scaled.trans Kbound) distant
  have freq : (a:ℝ)/q+t/(P:ℝ)^6 = α := by dsimp only [t]; field_simp; ring
  simpa only [freq] using h

end IntermediateArcs

private theorem append_representations {a b x y : ℕ}
    (hx : Represented a x) (hy : Represented b y) : Represented (a+b) (x+y) := by
  obtain ⟨xs, hx, px, sx⟩ := hx
  obtain ⟨ys, hy, py, sy⟩ := hy
  refine ⟨xs ++ ys, by simpa using Nat.add_le_add hx hy, ?_, by simp [sx,sy]⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (px z) (py z)

private theorem sum_representations {ι : Type*} (I : Finset ι) (budget value : ι → ℕ)
    (h : ∀ i ∈ I, Represented (budget i) (value i)) :
    Represented (∑ i ∈ I, budget i) (∑ i ∈ I, value i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact append_representations (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem fourier_sum {ι : Type*} (I : Finset ι) (f : ι → ℤ) (t : Circle) :
    fourier (∑ i ∈ I, f i) t = ∏ i ∈ I, fourier (f i) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, fourier_add, ih]

/-- Fourier orthogonality counts the ordered choices in the exponential sums. -/
private theorem mixed_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Finset ℕ) (w : ι → ℕ → ℕ) (N : ℕ) :
    (∫ t in (0:ℝ)..1, fourier (-(N:ℤ)) (t : Circle) *
       ∏ i, ∑ x ∈ R i, fourier (w i x : ℤ) (t : Circle)) =
      (((Fintype.piFinset R).filter (fun x => ∑ i, w i (x i) = N)).card : ℂ) := by
  classical
  let F (t : Circle) := ∏ i, ∑ x ∈ R i, fourier (w i x : ℤ) t
  let freq (x : ι → ℕ) : ℤ := (∑ i, w i (x i) : ℕ)
  have expand : F = ∑ x ∈ Fintype.piFinset R, (fourier (freq x) : Circle → ℂ) := by
    funext t
    dsimp only [F]
    rw [Finset.prod_univ_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro x _
    simp only [freq, Nat.cast_sum]
    exact (fourier_sum Finset.univ _ _).symm
  have coeff : fourierCoeff (T := 1) F (N : ℤ) =
      (((Fintype.piFinset R).filter (fun x => ∑ i, w i (x i) = N)).card : ℂ) := by
    rw [expand, fourierCoeff.sum]
    · simp only [Finset.sum_apply, fourierCoeff_fourier, Pi.single_apply]
      simp [freq, eq_comm, -Nat.cast_sum]
    · intro y _
      exact (fourier (freq y)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at coeff
  simpa only [F, div_one, one_smul, zero_add, smul_eq_mul] using coeff

set_option maxHeartbeats 1500000 in
/-- The real-part condition in Pillai's Lemma 17 implies the sixth-power representation in Lemma 18. -/
theorem representation_of_integral (N P : ℕ)
    (hpos : 0 < (∫ t in (0:ℝ)..1, fourier (-(N:ℤ)) (t : Circle) *
        (broadSum P (t : Circle)^19 * smallSum N (t : Circle)^2)).re) : Represented 63 N := by
  classical
  let R : (Fin 19 ⊕ Fin 2) → Finset ℕ :=
    Sum.elim (fun _ => Finset.Icc 1 P) (fun _ => smallValues N)
  let w : (Fin 19 ⊕ Fin 2) → ℕ → ℕ := Sum.elim (fun _ b => b^6) (fun _ u => u)
  let budget : (Fin 19 ⊕ Fin 2) → ℕ := Sum.elim (fun _ => 1) (fun _ => 22)
  have hc := mixed_count R w N
  simp only [Fintype.prod_sum_type, R, w, Sum.elim_inl, Sum.elim_inr, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  unfold broadSum smallSum at hpos
  rw [hc] at hpos
  simp only [Complex.natCast_re, Nat.cast_pos, Finset.card_pos] at hpos
  obtain ⟨f,hf⟩ := hpos
  obtain ⟨hR,he⟩ := Finset.mem_filter.mp hf
  change f ∈ Fintype.piFinset R at hR
  change ∑ i, w i (f i) = N at he
  have hin := Fintype.mem_piFinset.mp hR
  have each (i : Fin 19 ⊕ Fin 2) : Represented (budget i) (w i (f i)) := by
    cases i with
    | inl i =>
      have hb : f (.inl i) ∈ Finset.Icc 1 P := hin (.inl i)
      exact ⟨[f (.inl i)], by simp [budget], by simpa using (show 0 < f (.inl i) from (Finset.mem_Icc.mp hb).1), by simp [w]⟩
    | inr j =>
      have ha : f (.inr j) ∈ smallValues N := hin (.inr j)
      change Represented 22 (f (.inr j))
      exact (Finset.mem_filter.mp ha).2
  have h := sum_representations Finset.univ budget (fun i => w i (f i)) (fun i _ => each i)
  have count : ∑ i, budget i = 63 := by simp [budget, Fintype.sum_sum_type]
  simpa only [count, he] using h

/-- A positive circle-method integral for large N completes the registered conjecture. -/
theorem catalogue_of_integrals (large : ∀ N : ℕ, 2^10000 ≤ N → ∃ P : ℕ,
    0 < (∫ t in (0:ℝ)..1, fourier (-(N:ℤ)) (t : Circle) *
        (broadSum P (t : Circle)^19 * smallSum N (t : Circle)^2)).re) :
    ∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a252486.a n ≤ OMA.S_oeis_a252486.a 2 := by
  apply catalogue_of_large
  intro N hN
  obtain ⟨P,hP⟩ := large N hN
  exact representation_of_integral N P hP

/-- Pillai's three estimates together imply the registered bound for every index. -/
theorem catalogue_of_arc_bounds
    (large : ∀ N : ℕ, 2^10000 ≤ N → ∃ P : ℕ, Nonempty (ArcBounds N P)) :
    ∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a252486.a n ≤ OMA.S_oeis_a252486.a 2 := by
  apply catalogue_of_integrals
  intro N hN
  obtain ⟨P, ⟨a⟩⟩ := large N hN
  exact ⟨P, by simpa only [fullIntegrand, ordinaryIntegrand, mul_assoc] using
    positivity_of_arc_bounds hN a⟩

/-- Taking the first integer above the real sixth root puts every normalized
target m/P⁶ strictly below one, including the endpoint m=N. -/
def centralCutoff (N : ℕ) := Nat.nthRoot 6 N + 1

private theorem central_cutoff_bounds {N : ℕ} (hN : 2^10000≤N) :
    2^1600 ≤ centralCutoff N ∧
    (centralCutoff N:ℝ)^(991/1000:ℝ) ≤ 2*Real.exp ((991/1000)*logHeight N) := by
  have hn : 0<N := (pow_pos (by decide : 0<2) 10000).trans_le hN
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have hw := large_height hN
  have root : (Nat.nthRoot 6 N:ℝ) ≤ Real.exp (logHeight N) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by decide : 6≠0)).mp
    rw [← Real.exp_nat_mul]
    have eq : (6:ℝ)*logHeight N=Real.log (N:ℝ) := by unfold logHeight; ring
    rw [Nat.cast_ofNat,eq,Real.exp_log hn']
    exact_mod_cast (Nat.pow_nthRoot_le (n:=6) (a:=N) (Or.inl (by decide)))
  constructor
  · apply le_trans _ (Nat.le_succ (Nat.nthRoot 6 N))
    apply (Nat.le_nthRoot_iff (by decide : 6 ≠ 0)).mpr
    apply le_trans _ hN
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have p : (centralCutoff N:ℝ) ≤ 2*Real.exp (logHeight N) := by
    simp only [centralCutoff,Nat.cast_add,Nat.cast_one]
    linarith [Real.one_le_exp (show 0 ≤ logHeight N by linarith)]
  calc
    _ ≤ (2*Real.exp (logHeight N))^(991/1000:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) p (by norm_num)
    _ = (2:ℝ)^(991/1000:ℝ)*Real.exp ((991/1000)*logHeight N) := by
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (logHeight N)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (991/1000:ℝ)≤1)

private theorem central_budget (x X : ℝ) (hx : 1000 ≤ x)
    (density : Real.exp (6*(1-(5/6:ℝ)^22)*x)/(4*6^6) ≤ X) :
    (2*Real.exp ((991/1000)*x))^19 < majorLower x*X := by
  apply lt_of_lt_of_le _ (density_scaled_lower x X density)
  have h := small_logs.1
  have phi : 6*(5/6:ℝ)^22 < 11/100 := by norm_num
  have hp := mul_lt_mul_of_pos_right phi (by linarith : 0<x)
  rw [show (2:ℝ)*Real.exp ((991/1000)*x) = Real.exp (Real.log 2+(991/1000)*x) by
    rw [Real.exp_add,Real.exp_log (by norm_num)], ← Real.exp_nat_mul]
  apply Real.exp_lt_exp.mpr
  push_cast
  linarith

/-- The major-arc coefficient alone now suffices. The complement bound is unconditional. -/
theorem positivity_of_central {N : ℕ} (hN : 2^10000≤N)
    (main : ∀ m : ℤ, (N:ℤ)≤2*m → m≤N → majorLower (logHeight N) ≤
      (∫ α in centralArcs (centralCutoff N), ordinaryIntegrand (centralCutoff N) m α).re) :
    0 < (∫ α in (0:ℝ)..1, fullIntegrand N (centralCutoff N) α).re := by
  let P := centralCutoff N
  let E := centralArcs P
  let D := Set.Ioc (0:ℝ) 1 \ E
  let X := ((smallValues N).card:ℝ)
  let U := 2*Real.exp ((991/1000)*logHeight N)
  have hn : 0 < N := (pow_pos (by decide : 0<2) 10000).trans_le hN
  have density := density_height N hn
  have x_pos : 0<X := lt_trans (by positivity) density
  have sub : E ⊆ Set.Ioc 0 1 := Set.inter_subset_left
  have me : MeasurableSet E := centralArcs_measurable P
  have md : MeasurableSet D := measurableSet_Ioc.diff me
  have ds : D ⊆ Set.Ioc 0 1 := Set.sdiff_subset
  obtain ⟨big, cap⟩ := central_cutoff_bounds hN
  have hmajor := major_contribution N P E (sub.trans Set.Ioc_subset_Icc_self) _ main
  have minor : ‖∫ α in D, fullIntegrand N P α‖ ≤ U^19*X :=
    minor_contribution N P D md ds U (by dsimp [U]; positivity)
      (fun α h => (complement_bound P α big h.1 h.2).trans cap)
  have exact_sum : (∫ α in Set.Ioc (0:ℝ) 1, fullIntegrand N P α) =
      (∫ α in E, fullIntegrand N P α)+(∫ α in D, fullIntegrand N P α) := by
    dsimp only [D]
    rw [setIntegral_sdiff me ((full_cont N P).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) sub]
    abel
  have real_minor : -(∫ α in D, fullIntegrand N P α).re ≤ U^19*X :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans minor)
  have gap := mul_lt_mul_of_pos_right (central_budget _ _ (large_height hN) density.le) x_pos
  change majorLower (logHeight N)*X^2 ≤ _ at hmajor
  change U^19*X < majorLower (logHeight N)*X*X at gap
  change 0 < (∫ α in (0:ℝ)..1, fullIntegrand N P α).re
  rw [intervalIntegral.integral_of_le (by norm_num),exact_sum,Complex.add_re]
  nlinarith only [hmajor, real_minor, gap]

/-- A single uniform bound on the central Fourier coefficients implies OEIS A252486. -/
theorem catalogue_of_central
    (main : ∀ N : ℕ, 2^10000≤N → ∀ m : ℤ, (N:ℤ)≤2*m → m≤N →
      majorLower (logHeight N) ≤ (∫ α in centralArcs (centralCutoff N),
        ordinaryIntegrand (centralCutoff N) m α).re) :
    ∀ n : ℕ, 2≤n → OMA.S_oeis_a252486.a n ≤ OMA.S_oeis_a252486.a 2 := by
  apply catalogue_of_integrals
  intro N hN
  refine ⟨centralCutoff N, ?_⟩
  simpa only [fullIntegrand,ordinaryIntegrand,mul_assoc] using (positivity_of_central hN (main N hN))

namespace MajorArcs

open MeasureTheory Set Finset AddCircle
open scoped BigOperators

private def centers (Q : ℕ) : Finset (ℕ×ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ range Q).filter (fun p => p.2<p.1 ∧ p.2.Coprime p.1)

private theorem mem_centers {Q : ℕ} {p : ℕ×ℕ} :
    p∈centers Q ↔ 0<p.1 ∧ p.1≤Q ∧ p.2<p.1 ∧ p.2.Coprime p.1 := by
  simp only [centers,Finset.mem_filter,mem_product,Finset.mem_Icc,Finset.mem_range]
  omega

private def endpoints (Q : ℕ) : Finset (ℕ×ℕ) := insert (1,1) (centers Q)

private theorem mem_endpoints {Q : ℕ} (hQ : 0<Q) {p : ℕ×ℕ} :
    p∈endpoints Q ↔ 0<p.1 ∧ p.1≤Q ∧ p.2≤p.1 ∧ p.2.Coprime p.1 := by
  rw [endpoints,Finset.mem_insert,mem_centers]
  constructor
  · rintro (rfl | ⟨hp,hq,ha,hc⟩)
    · exact ⟨by decide,hQ,by decide,by decide⟩
    · exact ⟨hp,hq,ha.le,hc⟩
  · rintro ⟨hp,hq,ha,hc⟩
    rcases ha.lt_or_eq with h | h
    · exact Or.inr ⟨hp,hq,h,hc⟩
    · rw [h] at hc
      have one : p.1=1 := by simpa [Nat.Coprime] using hc
      exact Or.inl (Prod.ext one (h.trans one))

private noncomputable def center (p : ℕ×ℕ) : ℝ := (p.2:ℝ)/p.1

private def strip (d : ℝ) (p : ℕ×ℕ) : Set ℝ :=
  Set.Ioc 0 1 ∩ Set.Ioo (center p-d) (center p+d)

private theorem window {c H L x : ℝ} (hL : 0<L) :
    |(x-c)*L|<H ↔ x ∈ Set.Ioo (c-H/L) (c+H/L) := by
  rw [abs_mul,abs_of_pos hL,←lt_div_iff₀ hL,abs_lt]
  change _ ↔ _ ∧ _
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

private theorem small_radius {Q q : ℕ} {d : ℝ} (qq : 0<q) (bound : q≤Q)
    (hd : 0≤d) (small : 2*d*(Q:ℝ)^2<1) : d*(q:ℝ)<1 := by
  have qr : (1:ℝ)≤q := by exact_mod_cast qq
  have qQ : (q:ℝ)≤Q := by exact_mod_cast bound
  have Q1 : (1:ℝ)≤Q := qr.trans qQ
  have minor : (q:ℝ)≤(Q:ℝ)^2 := qQ.trans (by nlinarith)
  have once := mul_le_mul_of_nonneg_left minor hd
  nlinarith [mul_nonneg hd (sq_nonneg (Q:ℝ))]

private theorem cover {P Q : ℕ} (p0 : 0<P) (q0 : 0<Q)
    (cut : ∀ q : ℕ, q≤Q ↔ (q:ℝ)<(P:ℝ)^(1/6:ℝ))
    (small : 2*((P:ℝ)^(1/6:ℝ)/(P:ℝ)^6)*(Q:ℝ)^2<1) :
    centralArcs P = ⋃ p ∈ endpoints Q, strip ((P:ℝ)^(1/6:ℝ)/(P:ℝ)^6) p := by
  let d := (P:ℝ)^(1/6:ℝ)/(P:ℝ)^6
  have pr : 0 < (P:ℝ) := by exact_mod_cast p0
  have lp : 0 < (P:ℝ)^6 := pow_pos pr _
  have dp : 0≤d := by dsimp [d]; positivity
  ext x
  constructor
  · rintro ⟨unit,q,a,hq,cop,den,inside⟩
    have b := (cut q).mpr den
    have wind := (window lp).mp inside
    have qr : 0<(q:ℝ) := by exact_mod_cast hq
    have limit : a≤q := by
      by_contra! lo
      have ar : (q:ℝ)+1 ≤ a := by exact_mod_cast lo
      have w : (a:ℝ)/q < 1+d := by
        change (a:ℝ)/q-d<x ∧ _ at wind
        linarith [unit.2,wind.1]
      have z := (div_lt_iff₀ qr).mp w
      nlinarith [small_radius hq b dp small]
    exact Set.mem_iUnion.mpr ⟨(q,a),Set.mem_iUnion.mpr
      ⟨(mem_endpoints q0).mpr ⟨hq,b,limit,cop⟩,unit,wind⟩⟩
  · intro h
    obtain ⟨p,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hp,unit,wind⟩ := Set.mem_iUnion.mp h
    obtain ⟨hq,b,_,cop⟩ := (mem_endpoints q0).mp hp
    exact ⟨unit,p.1,p.2,hq,cop,(cut p.1).mp b,(window lp).mpr wind⟩

/- The reduced-fraction separation argument follows the seventh-power proof
of @JohannesDav in open-math-agents PR 166322. Here the widths are constant
and both copies of the endpoint are kept inside the original period. -/
private theorem fractions_unique {a q b r : ℕ} (hq : 0<q) (aq : a.Coprime q)
    (br : b.Coprime r) (h : a*r=b*q) : q=r ∧ a=b := by
  have d1 : q ∣ r := aq.symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _)
  have d2 : r ∣ q := br.symm.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm d1 d2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq h⟩

private theorem center_separation {H : ℕ} (hq : 0<H) {p p' : ℕ × ℕ} (hp : p∈endpoints H) (hp' : p'∈endpoints H)
    (hne : p≠p') :
    1 ≤ |center p-center p'| * (p.1:ℝ)*p'.1 := by
  obtain ⟨pq,_,_,pr⟩ := (mem_endpoints hq).mp hp
  obtain ⟨p'q,_,_,p'r⟩ := (mem_endpoints hq).mp hp'
  have neq : p.2*p'.1 ≠ p'.2*p.1 := by
    intro h
    obtain ⟨e1,e2⟩ := fractions_unique pq pr p'r h
    exact hne (Prod.ext e1 e2)
  have eqv : (center p-center p')*(p.1:ℝ)*p'.1 =
      (p.2*p'.1:ℕ)-(p'.2*p.1:ℕ) := by
    dsimp [center]; push_cast
    have h1 : (p.1:ℝ)≠0 := by exact_mod_cast pq.ne'
    have h2 : (p'.1:ℝ)≠0 := by exact_mod_cast p'q.ne'
    field_simp
  have hh := congrArg (fun x:ℝ => |x|) eqv
  simp only [abs_mul, Nat.abs_cast] at hh
  rw [hh]
  rcases lt_or_gt_of_ne neq with e|e
  · have step : ((p.2*p'.1:ℕ):ℝ)+1 ≤ (p'.2*p.1:ℕ) := by exact_mod_cast e
    rw [abs_of_nonpos (by linarith : ((p.2*p'.1:ℕ):ℝ)-(p'.2*p.1:ℕ)≤0)]
    linarith
  · have step : ((p'.2*p.1:ℕ):ℝ)+1 ≤ (p.2*p'.1:ℕ) := by exact_mod_cast e
    rw [abs_of_nonneg (by linarith : 0≤((p.2*p'.1:ℕ):ℝ)-(p'.2*p.1:ℕ))]
    linarith


private theorem disjoint_strips {Q : ℕ} {d : ℝ} (q0 : 0<Q) (hd : 0≤d)
    (small : 2*d*(Q:ℝ)^2<1) : (endpoints Q : Set (ℕ×ℕ)).PairwiseDisjoint (strip d) := by
  intro p hp z hz neq
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,pQ,_,_⟩ := (mem_endpoints q0).mp hp
  obtain ⟨_,zQ,_,_⟩ := (mem_endpoints q0).mp hz
  have gap := center_separation q0 hp hz neq
  have x1 := hx.2
  have y1 := hy.2
  have bound : |center p-center z| ≤ 2*d := abs_le.mpr
    ⟨by linarith [x1.2,y1.1],by linarith [x1.1,y1.2]⟩
  have first := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg p.1)) (Nat.cast_nonneg z.1)
  have pq : (p.1:ℝ)≤Q := by exact_mod_cast pQ
  have zq : (z.1:ℝ)≤Q := by exact_mod_cast zQ
  have prod := mul_le_mul pq zq (Nat.cast_nonneg z.1) (Nat.cast_nonneg Q)
  nlinarith [mul_le_mul_of_nonneg_left prod (show 0≤2*d by linarith)]

private theorem inside_period {Q : ℕ} {d : ℝ} (hd : 0≤d) (small : 2*d*(Q:ℝ)^2<1)
    {p : ℕ×ℕ} (hp : p∈centers Q) (pn : p≠(1,0)) :
    strip d p = Set.Ioo (center p-d) (center p+d) := by
  apply Set.inter_eq_right.mpr
  obtain ⟨q0,qQ,lt,cop⟩ := mem_centers.mp hp
  have a0 : 0<p.2 := by
    by_contra! h
    have ha : p.2=0 := by omega
    rw [ha] at cop
    exact pn (Prod.ext (by simpa using cop) ha)
  have qr : 0<(p.1:ℝ) := by exact_mod_cast q0
  have bound := small_radius q0 qQ hd small
  have low : d ≤ center p := (le_div_iff₀ qr).mpr
    (bound.le.trans (by exact_mod_cast a0))
  have high : center p ≤ 1-d := by
    apply (div_le_iff₀ qr).mpr
    have ar : (p.2:ℝ)+1≤p.1 := by exact_mod_cast lt
    linarith
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem zero_strip {d : ℝ} (_dp : 0<d) (d1 : d<1) :
    strip d (1,0) = Set.Ioo 0 d := by
  ext x
  simp only [strip,center,Nat.cast_one,Nat.cast_zero,zero_div,zero_sub,zero_add,
    Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioo]
  constructor
  · rintro ⟨hx,hy⟩; exact ⟨hx.1,hy.2⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨hx,hy.le.trans d1.le⟩,by linarith,hy⟩

private theorem one_strip {d : ℝ} (dp : 0<d) (d1 : d<1) :
    strip d (1,1) = Set.Ioc (1-d) 1 := by
  ext x
  simp only [strip,center,Nat.cast_one,div_one,
    Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioo]
  constructor
  · rintro ⟨hx,hy⟩; exact ⟨hy.1,hx.2⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨by linarith,hy⟩,hx,by linarith⟩

private theorem arc_integrals {P Q : ℕ} (p0 : 0<P) (q0 : 0<Q)
    (cut : ∀ q : ℕ, q≤Q ↔ (q:ℝ)<(P:ℝ)^(1/6:ℝ))
    (small : 2*((P:ℝ)^(1/6:ℝ)/(P:ℝ)^6)*(Q:ℝ)^2<1)
    (f : ℝ → ℂ) (hf : Continuous f) (per : ∀ x, f (x+1)=f x) :
    (∫ x in centralArcs P, f x) = ∑ p ∈ centers Q,
      ∫ x in center p-(P:ℝ)^(1/6:ℝ)/(P:ℝ)^6..center p+(P:ℝ)^(1/6:ℝ)/(P:ℝ)^6, f x := by
  let d := (P:ℝ)^(1/6:ℝ)/(P:ℝ)^6
  have pr : 0 < (P:ℝ) := by exact_mod_cast p0
  have dp : 0<d := by dsimp [d]; positivity
  have d1 : d<1 := by simpa using small_radius (q:=1) (by decide) q0 dp.le small
  have zero_mem : (1,0)∈centers Q := mem_centers.mpr ⟨by decide,q0,by decide,by decide⟩
  have one_out : (1,1)∉centers Q := fun h => (Nat.lt_irrefl 1) (mem_centers.mp h).2.2.1
  have integral_zero : (∫ x in strip d (1,0), f x) = ∫ x in (0:ℝ)..d, f x := by
    rw [zero_strip dp d1,intervalIntegral.integral_of_le dp.le,integral_Ioc_eq_integral_Ioo]
  have integral_one : (∫ x in strip d (1,1), f x) = ∫ x in -d..0, f x := by
    rw [one_strip dp d1,←intervalIntegral.integral_of_le (by linarith : 1-d≤1)]
    have sub := intervalIntegral.integral_comp_add_right (a:= -d) (b:=0) f 1
    simp only [per,zero_add] at sub
    rwa [show 1-d= -d+1 by ring,eq_comm]
  have full (p : ℕ×ℕ) (hp : p∈centers Q) :
      (∫ x in center p-d..center p+d, f x) = (∫ x in strip d p, f x)+
        (if p=(1,0) then ∫ x in strip d (1,1), f x else 0) := by
    by_cases z : p=(1,0)
    · subst p
      simp only [if_true,center,Nat.cast_zero,Nat.cast_one,div_one,zero_sub,zero_add,
        integral_zero,integral_one]
      rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]
    · rw [if_neg z,add_zero,inside_period dp.le small hp z,
        intervalIntegral.integral_of_le (by linarith : center p-d≤center p+d),
        integral_Ioc_eq_integral_Ioo]
  rw [cover p0 q0 cut small]
  change (∫ x in ⋃ p ∈ endpoints Q, strip d p, f x) = _
  rw [integral_biUnion_finset (μ:=volume) (s:=strip d) (endpoints Q) (fun _ _ => measurableSet_Ioc.inter measurableSet_Ioo)
    (disjoint_strips q0 dp.le small) (fun p _ => hf.integrableOn_Icc.mono_set
      (Set.inter_subset_left.trans Set.Ioc_subset_Icc_self))]
  change (∑ p ∈ endpoints Q, ∫ x in strip d p, f x) =
    ∑ p ∈ centers Q, ∫ x in center p-d..center p+d, f x
  rw [endpoints,Finset.sum_insert one_out,Finset.sum_congr rfl full,Finset.sum_add_distrib]
  simp [zero_mem,add_comm]

private theorem scaled_single (c T L : ℝ) (hL : 0<L) (f : ℝ→ℂ) :
    (L:ℂ)*(∫ x in c-T/L..c+T/L, f x) = ∫ t in -T..T, f (c+t/L) := by
  have h := intervalIntegral.integral_comp_mul_add (a:= -T) (b:=T) f (inv_ne_zero hL.ne') c
  have left : L⁻¹ * -T+c=c-T/L := by field_simp; ring
  have right : L⁻¹*T+c=c+T/L := by field_simp; ring
  rw [left,right,inv_inv,Complex.real_smul] at h
  rw [←h]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  congr 1
  ring

private theorem centers_primitive (Q : ℕ) (m : ℤ) :
    (∑ p ∈ centers Q, Arithmetic.coefficientTerm p.1 p.2 m) =
      ∑ q ∈ Finset.Icc 1 Q, Arithmetic.primitiveCoefficient q m := by
  classical
  simp only [centers,Finset.sum_filter,Finset.sum_product,Arithmetic.primitiveCoefficient]
  apply Finset.sum_congr rfl
  intro q hq
  have qr := (Finset.mem_Icc.mp hq).2
  calc
    _ = ∑ x ∈ range q, (if x<q ∧ x.Coprime q then Arithmetic.coefficientTerm q x m else 0) := by
      apply (Finset.sum_subset (Finset.range_mono qr) _).symm
      intro a _ h
      simp [show ¬a<q from fun e => h (Finset.mem_range.mpr e)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [Finset.mem_range.mp ha]

private theorem Fourier_norm (n : ℤ) (x : SixthPowerCover.Pillai.Circle) :
    ‖fourier n x‖=1 := by rw [fourier_apply, _root_.Circle.norm_coe]

private theorem broad_unit {P : ℕ} (p0 : 0<P) (x : ℝ) :
    ‖broadSum P (x:SixthPowerCover.Pillai.Circle)/(P:ℂ)‖≤1 := by
  rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast p0 : 0<(P:ℝ))]
  unfold broadSum
  apply (norm_sum_le _ _).trans
  simp only [Fourier_norm,Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,mul_one]
  simp

private theorem pow_error {u v : ℂ} (hu : ‖u‖≤1) (hv : ‖v‖≤1) (n : ℕ) :
    ‖u^n-v^n‖ ≤ n*‖u-v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : u^(n+1)-v^(n+1)=(u-v)*u^n + v*(u^n-v^n) := by ring
    rw [e]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_pow]
    have bound := mul_le_of_le_one_right (norm_nonneg (u-v))
      (pow_le_one₀ (norm_nonneg _) hu (n:=n))
    have bound2 := mul_le_of_le_one_left (norm_nonneg (u^n-v^n)) hv
    push_cast
    linarith

private noncomputable def scaledOrdinary (P : ℕ) (m : ℤ) (p : ℕ×ℕ) (t : ℝ) : ℂ :=
  ordinaryIntegrand P m (center p+t/(P:ℝ)^6)/(P:ℂ)^19

private theorem scaled_cont (P : ℕ) (m : ℤ) (p : ℕ×ℕ) :
    Continuous (scaledOrdinary P m p) := by
  unfold scaledOrdinary
  have := ordinary_cont P m
  fun_prop

private theorem approximation {P : ℕ} (p0 : 0<P) {H : ℝ} (hH : 1≤H)
    (m : ℤ) (p : ℕ×ℕ) (hq : 0<p.1) (qH : (p.1:ℝ)≤H) {t : ℝ} (ht : |t|≤H) :
    ‖scaledOrdinary P m p t -
      Arithmetic.coefficientTerm p.1 p.2 m * archKernel ((m:ℝ)/(P:ℝ)^6) t‖ ≤
      1024*H^2/(P:ℝ) := by
  let x := center p+t/(P:ℝ)^6
  let F := fourier (-m) (x:SixthPowerCover.Pillai.Circle)
  let U := broadSum P (x:SixthPowerCover.Pillai.Circle)/(P:ℂ)
  let V := completeSixth p.1 (p.2:ℤ)*broadIntegral t
  have pr : 0<(P:ℝ) := by exact_mod_cast p0
  have pc : (P:ℂ)≠0 := by exact_mod_cast p0.ne'
  have expph : F = fourier (-m) ((center p:ℝ):SixthPowerCover.Pillai.Circle)*
      Complex.exp (↑(-2*Real.pi*t*((m:ℝ)/(P:ℝ)^6):ℝ)*Complex.I) := by
    dsimp only [F,x]
    rw [fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have exactU : scaledOrdinary P m p t = F*U^19 := by
    change F*(_)^19/(P:ℂ)^19=F*(_/(P:ℂ))^19
    rw [div_pow,mul_div_assoc]
  have exactV : Arithmetic.coefficientTerm p.1 p.2 m * archKernel ((m:ℝ)/(P:ℝ)^6) t = F*V^19 := by
    rw [expph]
    dsimp only [Arithmetic.coefficientTerm,archKernel,V,center]
    rw [mul_pow]
    ring
  rw [exactU,exactV,←mul_sub,norm_mul,show ‖F‖=1 from Fourier_norm _ _,one_mul]
  have ub : ‖U‖≤1 := broad_unit p0 _
  have vb : ‖V‖≤1 := by
    dsimp only [V]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (broadIntegral_le_one _)).trans
      (completeSixth_norm _ _ hq)
  have appr := broad_rational_approx P p.1 (p.2:ℤ) t hq p0
  push_cast at appr
  change ‖U-V‖ ≤ _ at appr
  apply (pow_error ub vb 19).trans
  push_cast
  apply (mul_le_mul_of_nonneg_left appr (by norm_num : (0:ℝ)≤19)).trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ pr.le
  have h1 : 0≤H := by linarith
  have hS : H≤H^2 := by nlinarith
  have first : 2+2*(p.1:ℝ)≤4*H^2 := by linarith
  have second : (2*(p.1:ℝ)+1)*(2*Real.pi)≤24*H := by
    have a : 2*(p.1:ℝ)+1≤3*H := by linarith
    have b : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    nlinarith [mul_le_mul a b (by positivity) (by positivity)]
  have both := mul_le_mul second ht (abs_nonneg t) (by positivity)
  nlinarith

private theorem single_error {P : ℕ} (p0 : 0<P) {H : ℝ} (hH : 1≤H)
    (m : ℤ) (p : ℕ×ℕ) (hq : 0<p.1) (qH : (p.1:ℝ)≤H) :
    ‖(∫ t in -H..H, scaledOrdinary P m p t) -
      Arithmetic.coefficientTerm p.1 p.2 m * archSlice H ((m:ℝ)/(P:ℝ)^6)‖ ≤
      2048*H^3/(P:ℝ) := by
  let C := Arithmetic.coefficientTerm p.1 p.2 m
  let z := (m:ℝ)/(P:ℝ)^6
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:= -H) (b:=H)
    (f:=fun t => scaledOrdinary P m p t-C*archKernel z t) (C:=1024*H^2/(P:ℝ)) (by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact approximation p0 hH m p hq qH (abs_le.mpr ⟨ht.1.le,ht.2⟩))
  change ‖(∫ t in -H..H, scaledOrdinary P m p t)-C*(∫ t in -H..H, archKernel z t)‖ ≤ _
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (f:=scaledOrdinary P m p) (g:=fun t => C*archKernel z t)
      ((scaled_cont P m p).intervalIntegrable _ _)
      ((continuous_const.mul (archKernel_continuous _)).intervalIntegrable _ _)]
  apply b.trans_eq
  rw [abs_of_nonneg (by linarith : 0≤H- -H)]
  ring

private theorem exact_scaled {P Q : ℕ} (p0 : 0<P) (q0 : 0<Q) (m : ℤ)
    (cut : ∀ q : ℕ, q≤Q ↔ (q:ℝ)<(P:ℝ)^(1/6:ℝ))
    (small : 2*((P:ℝ)^(1/6:ℝ)/(P:ℝ)^6)*(Q:ℝ)^2<1) :
    (∫ x in centralArcs P, ordinaryIntegrand P m x)/(P:ℂ)^13 =
      ∑ p ∈ centers Q, ∫ t in -((P:ℝ)^(1/6:ℝ))..(P:ℝ)^(1/6:ℝ), scaledOrdinary P m p t := by
  have pc : (P:ℂ)≠0 := by exact_mod_cast p0.ne'
  have hp : 0 < (P:ℝ) := by exact_mod_cast p0
  have per (x : ℝ) : ordinaryIntegrand P m (x+1) = ordinaryIntegrand P m x := by
    simp only [ordinaryIntegrand,AddCircle.coe_add_period]
  rw [arc_integrals p0 q0 cut small _ (ordinary_cont P m) per,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  let H := (P:ℝ)^(1/6:ℝ)
  let L := (P:ℝ)^6
  let f := ordinaryIntegrand P m
  have sc := scaled_single (center p) H L (pow_pos hp _) f
  change (∫ x in center p-H/L..center p+H/L, f x)/(P:ℂ)^13 =
    ∫ t in -H..H, f (center p+t/L)/(P:ℂ)^19
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  simp only [←div_eq_mul_inv]
  rw [←sc]
  dsimp only [L]
  push_cast
  field_simp

private theorem width_six {P : ℕ} (_p0 : 0<P) :
    ((P:ℝ)^(1/6:ℝ))^6=(P:ℝ) := by
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg P)]
  norm_num

private theorem width_large {P : ℕ} (big : 2^1600≤P) :
    (2:ℝ)^240 < (P:ℝ)^(1/6:ℝ) := by
  have hp : 0<P := (pow_pos (by decide : 0<2) 1600).trans_le big
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6≠0)).mp
  rw [width_six hp,←pow_mul]
  have gap := pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) (by decide : 240*6 < 1600)
  exact gap.trans_le (by exact_mod_cast big)

private theorem cutoff_parameters {P : ℕ} (big : 2^1600≤P) :
    ∃ Q : ℕ, 2^240 ≤ Q ∧ (∀ q : ℕ, q≤Q ↔ (q:ℝ)<(P:ℝ)^(1/6:ℝ)) ∧
      2*((P:ℝ)^(1/6:ℝ)/(P:ℝ)^6)*(Q:ℝ)^2<1 := by
  let H := (P:ℝ)^(1/6:ℝ)
  let Q := ⌈H⌉₊-1
  have Hbig : (2:ℝ)^240<H := width_large big
  have H2 : 2<H := (by norm_num : (2:ℝ)≤2^240).trans_lt Hbig
  have H0 : 0<H := by linarith
  have cp : 0<⌈H⌉₊ := Nat.ceil_pos.mpr H0
  have cut (q : ℕ) : q≤Q ↔ (q:ℝ)<H := by rw [← Nat.lt_ceil]; dsimp only [Q]; omega
  have QB := (cut (2^240)).mpr (by exact_mod_cast Hbig)
  refine ⟨Q,QB,cut,?_⟩
  have hp : 0<P := (pow_pos (by decide : 0<2) 1600).trans_le big
  have pr : 0<(P:ℝ) := by exact_mod_cast hp
  have qH : (Q:ℝ)≤H := ((cut Q).mp le_rfl).le
  have h3 : 2<H^3 := by nlinarith [show (2:ℝ)^3≤H^3 from pow_le_pow_left₀ (by norm_num) H2.le 3]
  have cubed := mul_lt_mul_of_pos_right h3 (pow_pos H0 3)
  have id : H^6=(P:ℝ) := width_six hp
  have ps : (P:ℝ)≤(P:ℝ)^6 := by
    simpa only [pow_one] using pow_le_pow_right₀ (a:=(P:ℝ)) (by exact_mod_cast hp : (1:ℝ)≤P)
      (by decide : 1≤6)
  have left := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) qH 2)
    (show 0≤2*H by positivity)
  change 2*(H/(P:ℝ)^6)*(Q:ℝ)^2<1
  rw [show 2*(H/(P:ℝ)^6)*(Q:ℝ)^2=(2*H*(Q:ℝ)^2)/(P:ℝ)^6 by ring,
    div_lt_one (pow_pos pr _)]
  nlinarith

private theorem global_error {P Q : ℕ} (big : 2^1600≤P) (qbig : 2^240 ≤ Q) (m : ℤ)
    (cut : ∀ q : ℕ, q≤Q ↔ (q:ℝ)<(P:ℝ)^(1/6:ℝ))
    (small : 2*((P:ℝ)^(1/6:ℝ)/(P:ℝ)^6)*(Q:ℝ)^2<1) :
    ‖(∫ x in centralArcs P, ordinaryIntegrand P m x)/(P:ℂ)^13 -
      (∑ q ∈ Finset.Icc 1 Q, Arithmetic.primitiveCoefficient q m)*
        archSlice ((P:ℝ)^(1/6:ℝ)) ((m:ℝ)/(P:ℝ)^6)‖ ≤ 1/(2:ℝ)^40 := by
  let H := (P:ℝ)^(1/6:ℝ)
  let z := (m:ℝ)/(P:ℝ)^6
  have Hbig : (2:ℝ)^240 < H := width_large big
  have H1 : 1≤H := (by norm_num : (1:ℝ)≤2^240).trans Hbig.le
  have H0 : 0<H := by linarith
  have p0 : 0<P := (pow_pos (by decide : 0<2) 1600).trans_le big
  have q0 : 0<Q := (pow_pos (by decide : 0<2) 240).trans_le qbig
  have qH : (Q:ℝ)≤H := ((cut Q).mp le_rfl).le
  have count : (centers Q).card ≤ Q*Q := by
    unfold centers
    apply (Finset.card_filter_le ..).trans
    simp [Finset.card_product,Nat.card_Icc]
  have countR : ((centers Q).card:ℝ) ≤ H^2 := by
    have qq : ((centers Q).card:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast (show (centers Q).card ≤ Q^2 by simpa [pow_two] using count)
    exact qq.trans (pow_le_pow_left₀ (Nat.cast_nonneg Q) qH 2)
  rw [exact_scaled p0 q0 m cut small,←centers_primitive Q m,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ centers Q, 2048*H^3/(P:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hq,qQ,_,_⟩ := mem_centers.mp hp
      exact single_error p0 H1 m p hq ((by exact_mod_cast qQ : (p.1:ℝ)≤Q).trans qH)
    _ ≤ H^2*(2048*H^3/(P:ℝ)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right countR (by positivity)
    _ = 2048/H := by
      rw [←show H^6=(P:ℝ) from width_six p0]
      field_simp
    _ ≤ 2048/(2:ℝ)^240 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) Hbig.le
    _ ≤ _ := by norm_num

theorem central_normalized {P : ℕ} (big : 2^1600≤P) (m : ℤ)
    (hz : 3/8 ≤ (m:ℝ)/(P:ℝ)^6) (hz1 : (m:ℝ)/(P:ℝ)^6 < 1) :
    (1/2^27:ℝ) ≤ ((∫ x in centralArcs P, ordinaryIntegrand P m x)/(P:ℂ)^13).re := by
  obtain ⟨Q,qbig,cut,small⟩ := cutoff_parameters big
  have miss := global_error big qbig m cut small
  have realerr := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans miss)
  rw [Complex.sub_re] at realerr
  have main := singular_product_lower qbig (width_large big).le hz hz1 m
  linarith

private theorem target_parameters {N : ℕ} (hN : 2^10000 ≤ N) {m : ℤ}
    (hlo : (N:ℤ) ≤ 2*m) (hhi : m≤N) :
    2^1600 ≤ centralCutoff N ∧ 3/8 ≤ (m:ℝ)/(centralCutoff N:ℝ)^6 ∧
      (m:ℝ)/(centralCutoff N:ℝ)^6 < 1 ∧ Real.exp (logHeight N) ≤ (centralCutoff N:ℝ) := by
  let b := Nat.nthRoot 6 N
  let P := centralCutoff N
  have hp : P=b+1 := rfl
  have big : 2^1600 ≤ P := (central_cutoff_bounds hN).1
  have pp : 0<P := by rw [hp]; omega
  have pr : 0<(P:ℝ) := by exact_mod_cast pp
  have p6 : 0 < (P:ℝ)^6 := pow_pos pr _
  have base : (b:ℝ)^6 ≤ (N:ℝ) := by
    exact_mod_cast (Nat.pow_nthRoot_le (n:=6) (a:=N) (Or.inl (by decide)))
  have next : (N:ℝ)<(P:ℝ)^6 := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one (n:=6) (by decide) N)
  have small : 100≤b := by
    have h := ((by decide : 101≤2^7).trans
      ((Nat.pow_le_pow_right (by decide : 0<2) (by decide : 7≤1600)).trans big))
    change 101 ≤ b+1 at h
    omega
  have b100 : (100:ℝ) ≤ b := by exact_mod_cast small
  have cap : (P:ℝ) ≤ (101/100)*(b:ℝ) := by rw [hp]; push_cast; linarith
  have cap6 : (P:ℝ)^6 ≤ (4/3)*(N:ℝ) := calc
    _ ≤ ((101/100)*(b:ℝ))^6 := pow_le_pow_left₀ pr.le cap 6
    _ = (101/100:ℝ)^6*(b:ℝ)^6 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul (by norm_num) base (by positivity) (by norm_num)
  have low : (N:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hlo
  have hi : (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast hhi
  refine ⟨big,(le_div_iff₀ p6).mpr (by linarith),
    (div_lt_one p6).mpr (hi.trans_lt next),?_⟩
  have np : 0 < (N:ℝ) := by
    exact_mod_cast ((pow_pos (by decide : 0<2) 10000).trans_le hN)
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le pr.le (by decide : 6≠0)).mp
  rw [← Real.exp_nat_mul]
  have e : (6:ℝ)*logHeight N = Real.log (N:ℝ) := by unfold logHeight; ring
  rw [Nat.cast_ofNat,e,Real.exp_log np]
  exact next.le

private theorem re_ratio (x : ℂ) (r : ℝ) :
    (x/(r:ℂ)^13).re=x.re/r^13 := by
  rw [←Complex.ofReal_pow,Complex.div_ofReal_re]

/-- The lower bound for the original major-arc integral with no analytic hypotheses. -/
theorem central_main {N : ℕ} (hN : 2^10000≤N) (m : ℤ) (hlo : (N:ℤ)≤2*m) (hhi : m≤N) :
    majorLower (logHeight N) ≤ (∫ α in centralArcs (centralCutoff N),
      ordinaryIntegrand (centralCutoff N) m α).re := by
  let P := centralCutoff N
  obtain ⟨big,hz,hz1,hP⟩ := target_parameters hN hlo hhi
  have pr : 0 < (P:ℝ) := by
    exact_mod_cast ((pow_pos (by decide : 0<2) 1600).trans_le big)
  have h := central_normalized big m hz hz1
  change (1/2^27:ℝ) ≤ ((∫ x in centralArcs P, ordinaryIntegrand P m x)/((P:ℝ):ℂ)^13).re at h
  rw [re_ratio] at h
  have low := (le_div_iff₀ (pow_pos pr 13)).mp h
  have expConst : Real.exp (-20) ≤ 1/(2:ℝ)^27 := calc
    _ ≤ Real.exp (-(27*Real.log 2)) := Real.exp_le_exp.mpr (by linarith [Real.log_two_lt_d9])
    _ = _ := by
      rw [Real.exp_neg,show 27*Real.log 2=(27:ℕ)*Real.log 2 by norm_num,Real.exp_nat_mul,
        Real.exp_log (by norm_num),one_div]
  have expHeight : Real.exp (13*logHeight N) ≤ (P:ℝ)^13 := by
    rw [show 13*logHeight N=(13:ℕ)*logHeight N by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hP 13
  unfold majorLower
  rw [sub_eq_add_neg,Real.exp_add]
  exact (mul_le_mul expHeight expConst (Real.exp_pos _).le (pow_nonneg pr.le 13)).trans
    ((mul_comm ..).le.trans low)

/-- The OEIS conjecture holds for every n greater than or equal to two. -/
theorem catalogue : ∀ n : ℕ, 2≤n → OMA.S_oeis_a252486.a n ≤ OMA.S_oeis_a252486.a 2 :=
  catalogue_of_central (fun _ hN m hlo hhi => central_main hN m hlo hhi)

end MajorArcs

end Pillai

end SixthPowerCover

/-- The maximum is attained at the initial term of OEIS A252486. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a252486.main :=
  SixthPowerCover.Pillai.MajorArcs.catalogue
