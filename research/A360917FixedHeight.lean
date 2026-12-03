import Mathlib

/-!
# Eventual periodicity for fixed-height grid paths

Finite integer-weighted directed walks, represented by their successive
vertices and cumulative gains. A directed edge may have several weights.
-/

namespace StripWalks

universe u
variable {V : Type u} {E : V → V → ℤ → Prop}

structure Walk (E : V → V → ℤ → Prop) where
  len : ℕ
  vertex : ℕ → V
  level : ℕ → ℤ
  valid : ∀ i, i < len → E (vertex i) (vertex (i + 1)) (level (i + 1) - level i)

namespace Walk

def first (p : Walk E) := p.vertex 0
def last (p : Walk E) := p.vertex p.len
def gain (p : Walk E) := p.level p.len - p.level 0
def Stays (p : Walk E) (S : V → Prop) : Prop := ∀ i, i ≤ p.len → S (p.vertex i)

def point (x : V) : Walk E := ⟨0, fun _ => x, fun _ => 0, by simp⟩

def part (p : Walk E) (i k : ℕ) (h : i + k ≤ p.len) : Walk E where
  len := k
  vertex t := p.vertex (i + t)
  level t := p.level (i + t)
  valid t ht := by simpa only [Nat.add_assoc] using p.valid (i + t) (by omega)

@[simp] theorem part_first (p : Walk E) (i k : ℕ) (h) :
    (p.part i k h).first = p.vertex i := by simp [part, first]
@[simp] theorem part_last (p : Walk E) (i k : ℕ) (h) :
    (p.part i k h).last = p.vertex (i + k) := rfl
@[simp] theorem part_len (p : Walk E) (i k : ℕ) (h) :
    (p.part i k h).len = k := rfl
@[simp] theorem part_gain (p : Walk E) (i k : ℕ) (h) :
    (p.part i k h).gain = p.level (i + k) - p.level i := by simp [part, gain]

theorem part_stays (p : Walk E) (i k : ℕ) (h) {S : V → Prop} (hs : p.Stays S) :
    (p.part i k h).Stays S := by
  intro t ht
  exact hs (i + t) (by change t ≤ k at ht; omega)

def join (p q : Walk E) (link : p.last = q.first) : Walk E where
  len := p.len + q.len
  vertex i := if i ≤ p.len then p.vertex i else q.vertex (i - p.len)
  level i := if i ≤ p.len then p.level i else p.level p.len + (q.level (i - p.len) - q.level 0)
  valid i hi := by
    by_cases left : i < p.len
    · simpa only [if_pos (show i ≤ p.len by omega), if_pos (show i + 1 ≤ p.len by omega)]
        using p.valid i left
    · by_cases mid : i = p.len
      · subst i
        have next : p.len + 1 - p.len = 1 := by omega
        simp only [le_refl, if_true, if_neg (show ¬ p.len + 1 ≤ p.len by omega), next]
        change E p.last (q.vertex 1) _
        rw [link]
        rw [show p.level p.len + (q.level 1 - q.level 0) - p.level p.len = q.level 1 - q.level 0 by omega]
        exact q.valid 0 (by omega)
      · have step : i + 1 - p.len = (i - p.len) + 1 := by omega
        simp only [if_neg (show ¬ i ≤ p.len by omega), if_neg (show ¬ i + 1 ≤ p.len by omega), step]
        convert q.valid (i - p.len) (by omega) using 1; omega

@[simp] theorem join_len (p q : Walk E) (h) : (p.join q h).len = p.len + q.len := rfl
@[simp] theorem join_first (p q : Walk E) (h) : (p.join q h).first = p.first := by
  simp [join, first]
@[simp] theorem join_last (p q : Walk E) (h) : (p.join q h).last = q.last := by
  by_cases hz : q.len = 0
  · simpa [join, last, hz, first] using h
  · simp [join, last, show ¬p.len + q.len ≤ p.len by omega]
@[simp] theorem join_gain (p q : Walk E) (h) : (p.join q h).gain = p.gain + q.gain := by
  by_cases hz : q.len = 0
  · simp [join, gain, hz]
  · simp [join, gain, show ¬p.len + q.len ≤ p.len by omega]
    omega

theorem join_stays (p q : Walk E) (h) {S : V → Prop} (hp : p.Stays S) (hq : q.Stays S) :
    (p.join q h).Stays S := by
  intro i hi
  change i ≤ p.len + q.len at hi
  by_cases hc : i ≤ p.len
  · simpa [join, hc] using hp i hc
  · simpa [join, hc] using hq (i - p.len) (by omega)

theorem cut (p : Walk E) {i j : ℕ} (hij : i < j) (hj : j ≤ p.len)
    (equal : p.vertex i = p.vertex j) :
    ∃ q c : Walk E, q.first = p.first ∧ q.last = p.last ∧
      c.first = p.vertex i ∧ c.last = c.first ∧ c.len = j - i ∧
      q.len = p.len - (j-i) ∧ q.gain + c.gain = p.gain ∧
      ∀ S, p.Stays S → q.Stays S := by
  let a := p.part 0 i (by omega)
  let b := p.part j (p.len-j) (by omega)
  let c := p.part i (j-i) (by omega)
  have link : a.last = b.first := by simpa [a, b] using equal
  refine ⟨a.join b link, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [join_first]; exact part_first p 0 i _
  · rw [join_last]; exact congrArg p.vertex (show j + (p.len-j) = p.len by omega)
  · simp [c]
  · simpa [c, show i + (j-i) = j by omega] using equal.symm
  · rfl
  · simp [a, b]; omega
  · rw [join_gain]
    simp only [a, b, c, part_gain, Nat.zero_add, show i+(j-i)=j by omega,
      show j+(p.len-j)=p.len by omega]
    unfold gain; omega
  · intro S hs
    exact join_stays _ _ _ (part_stays _ _ _ _ hs) (part_stays _ _ _ _ hs)

theorem repeat_positions [Fintype V] (p : Walk E) (cap d : ℕ) (hd : 0 < d)
    (count : Fintype.card V * d ≤ cap) :
    ∃ i j : ℕ, i < j ∧ j ≤ cap ∧ p.vertex i = p.vertex j ∧ i ≡ j [MOD d] := by
  let f (i : Fin (cap+1)) : V × Fin d := ⟨p.vertex i, ⟨i.val % d, Nat.mod_lt _ hd⟩⟩
  obtain ⟨i, j, hij, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hv : p.vertex i = p.vertex j := congrArg Prod.fst eq
  have hr : i.val ≡ j.val [MOD d] := congrArg (fun z : V × Fin d => z.2.val) eq
  by_cases h : i.val < j.val
  · exact ⟨i, j, h, by omega, hv, hr⟩
  · exact ⟨j, i, by omega, by omega, hv.symm, hr.symm⟩

/-- All closed walks have nonpositive gain if the ones up through the state count do. -/
theorem closed_nonpositive [Fintype V]
    (short : ∀ p : Walk E, p.last = p.first → p.len ≤ Fintype.card V → p.gain ≤ 0)
    (p : Walk E) (hc : p.last = p.first) : p.gain ≤ 0 := by
  generalize hn : p.len = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases small : n ≤ Fintype.card V
    · exact short p hc (hn ▸ small)
    · obtain ⟨i,j,hij,hj,he,_⟩ := repeat_positions p (Fintype.card V) 1 (by decide) (by simp)
      obtain ⟨q,c,hqf,hql,_,hcc,hcl,hqlen,hg,_⟩ := cut p hij (by omega) he
      have hq := ih q.len (by omega) q (hql.trans (hc.trans hqf.symm)) rfl
      have hc' := short c hcc (by omega)
      omega

/-- Erase repeated state-residue pairs. Keeping their gains can only improve the original walk. -/
theorem shorten_mod [Fintype V]
    (nonpos : ∀ c : Walk E, c.last = c.first → c.gain ≤ 0) (d : ℕ) (hd : 0 < d)
    (p : Walk E) : ∃ q : Walk E, q.first = p.first ∧ q.last = p.last ∧
      q.len < Fintype.card V * d ∧ q.len ≡ p.len [MOD d] ∧ p.gain ≤ q.gain := by
  generalize hn : p.len = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases small : n < Fintype.card V * d
    · exact ⟨p,rfl,rfl,hn ▸ small, by rw [hn], le_rfl⟩
    · obtain ⟨i,j,hij,hj,he,hr⟩ := repeat_positions p n d hd (by omega)
      obtain ⟨q,c,hqf,hql,_,hcc,_,hqlen,hg,_⟩ := cut p hij (by omega) he
      obtain ⟨t,htf,htl,htn,htmod,htg⟩ := ih q.len (by omega) q rfl
      have hdiv : d ∣ p.len - q.len := by
        rw [show p.len - q.len = j - i by omega]
        exact (Nat.modEq_iff_dvd' (by omega)).mp hr
      have hcon : q.len ≡ p.len [MOD d] := (Nat.modEq_iff_dvd' (by omega)).mpr hdiv
      refine ⟨t,htf.trans hqf,htl.trans hql,htn,?_,?_⟩
      · simpa only [← hn] using htmod.trans hcon
      · have := nonpos c hcc; omega

theorem gain_le (p : Walk E) (W : ℤ) (limit : ∀ x y z, E x y z → z ≤ W) :
    p.gain ≤ (p.len : ℤ) * W := by
  have h (i : ℕ) (hi : i ≤ p.len) : p.level i - p.level 0 ≤ (i : ℤ) * W := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hs := limit _ _ _ (p.valid i (by omega))
      have hh := ih (by omega)
      rw [Nat.cast_succ, add_mul, one_mul]
      omega
  exact h _ le_rfl

theorem le_gain (p : Walk E) (w : ℤ) (limit : ∀ x y z, E x y z → w ≤ z) :
    (p.len : ℤ) * w ≤ p.gain := by
  have h (i : ℕ) (hi : i ≤ p.len) : (i : ℤ) * w ≤ p.level i - p.level 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hs := limit _ _ _ (p.valid i (by omega))
      have hh := ih (by omega)
      rw [Nat.cast_succ, add_mul, one_mul]
      omega
  exact h _ le_rfl

def Critical [Fintype V] (E : V → V → ℤ → Prop) (v : V) : Prop :=
  ∃ c : Walk E, c.first = v ∧ c.last = v ∧ 0 < c.len ∧
    c.len ≤ Fintype.card V ∧ c.gain = 0

/-- A walk avoiding every short zero-gain circuit loses at least one unit for
every closed segment extracted from its first N steps. -/
theorem avoiding_bound [Fintype V] (W : ℤ) (hW : 0 ≤ W)
    (edge_le : ∀ x y z, E x y z → z ≤ W)
    (nonpos : ∀ c : Walk E, c.last = c.first → c.gain ≤ 0)
    (p : Walk E) (avoid : p.Stays (fun v => ¬ Critical E v)) :
    (p.len : ℤ) + (Fintype.card V : ℤ) * p.gain ≤
      ((Fintype.card V : ℤ) - 1) + (Fintype.card V : ℤ) * (((Fintype.card V : ℤ) - 1) * W) := by
  generalize hn : p.len = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases small : n < Fintype.card V
    · have hs : (n : ℤ) ≤ (Fintype.card V : ℤ) - 1 := by omega
      have hs' : (p.len : ℤ) ≤ (Fintype.card V : ℤ) - 1 := by omega
      have hg := (gain_le p W edge_le).trans (mul_le_mul_of_nonneg_right hs' hW)
      exact add_le_add hs (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
    · obtain ⟨i,j,hij,hj,he,_⟩ := repeat_positions p (Fintype.card V) 1 (by decide) (by simp)
      obtain ⟨q,c,_,_,hcf,hcc,hcl,hqlen,hg,stays⟩ := cut p hij (by omega) he
      have negative : c.gain ≤ -1 := by
        have hg0 := nonpos c hcc
        by_contra bad
        exact avoid i (by omega) ⟨c,hcf,hcc.trans hcf,by omega,by omega,by omega⟩
      have hq := ih q.len (by omega) q (stays _ avoid) rfl
      have hgain : p.gain + 1 ≤ q.gain := by omega
      have hmul := mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α := ℤ) (Fintype.card V))
      rw [mul_add, mul_one] at hmul
      omega

theorem critical_visit [Fintype V] (W H : ℤ) (hW : 0 ≤ W)
    (edge_le : ∀ x y z, E x y z → z ≤ W)
    (nonpos : ∀ c : Walk E, c.last = c.first → c.gain ≤ 0)
    (p : Walk E) (floor : -H ≤ p.gain)
    (large : (Fintype.card V : ℤ) + Fintype.card V * (((Fintype.card V : ℤ) - 1) * W + H) ≤ p.len) :
    ∃ i, i ≤ p.len ∧ Critical E (p.vertex i) := by
  by_contra! h
  have upper := avoiding_bound W hW edge_le nonpos p h
  have low := mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg (α := ℤ) (Fintype.card V))
  rw [mul_neg] at low
  rw [mul_add] at large
  omega

theorem repeat_cycle (c : Walk E) (closed : c.last = c.first) (k : ℕ) :
    ∃ q : Walk E, q.first = c.first ∧ q.last = c.first ∧
      q.len = k * c.len ∧ q.gain = (k : ℤ) * c.gain := by
  induction k with
  | zero => exact ⟨point c.first, rfl, rfl, by simp [point], by simp [point, gain]⟩
  | succ k ih =>
    obtain ⟨q,hf,hl,hn,hg⟩ := ih
    refine ⟨q.join c hl, by simpa, by simpa, ?_, ?_⟩
    · simp [hn, Nat.succ_mul]
    · simp [hg, add_mul]

/-- A walk passing a critical vertex can be retimed to any sufficiently long
length congruent modulo the chosen critical circuit. Its endpoints are unchanged. -/
theorem retime [Fintype V]
    (nonpos : ∀ c : Walk E, c.last = c.first → c.gain ≤ 0)
    (p : Walk E) {i : ℕ} (hi : i ≤ p.len) (critical : Critical E (p.vertex i))
    (n : ℕ) (long : 2 * Fintype.card V * Fintype.card V ≤ n)
    (congruent : ∀ d, 0 < d → d ≤ Fintype.card V → p.len ≡ n [MOD d]) :
    ∃ q : Walk E, q.first = p.first ∧ q.last = p.last ∧ q.len = n ∧ p.gain ≤ q.gain := by
  obtain ⟨c,hcf,hcl,hpos,hbound,hzero⟩ := critical
  let left := p.part 0 i (by omega)
  let right := p.part i (p.len-i) (by omega)
  obtain ⟨a,haf,hal,haLen,haMod,haGain⟩ := shorten_mod nonpos c.len hpos left
  obtain ⟨b,hbf,hbl,hbLen,hbMod,hbGain⟩ := shorten_mod nonpos c.len hpos right
  have pairBound := Nat.mul_le_mul_left (Fintype.card V) hbound
  have shortEnough : a.len + b.len ≤ n := by nlinarith only [haLen,hbLen,pairBound,long]
  have eqLen : left.len + right.len = p.len := by change i + (p.len-i) = p.len; omega
  have eqMod := haMod.add hbMod
  rw [eqLen] at eqMod
  have divides := (Nat.modEq_iff_dvd' shortEnough).mp (eqMod.trans (congruent _ hpos hbound))
  obtain ⟨k,hk⟩ := divides
  obtain ⟨mid,hmf,hml,hmLen,hmGain⟩ := repeat_cycle c (hcl.trans hcf.symm) k
  have leftEnds : a.last = mid.first := by simpa [left, hmf, hcf] using hal
  have rightStarts : (a.join mid leftEnds).last = b.first := by
    rw [join_last, hml, hcf, hbf, part_first]
  let q := (a.join mid leftEnds).join b rightStarts
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · simpa only [q, join_first] using (show a.first = p.first from haf.trans (part_first p 0 i _))
  · rw [show q.last = b.last by simp [q], hbl, part_last]
    exact congrArg p.vertex (show i + (p.len-i) = p.len by omega)
  · simp only [q, join_len, hmLen, Nat.mul_comm k c.len]
    omega
  · simp only [q, join_gain, hmGain, hzero, mul_zero, add_zero]
    simp only [left, right, part_gain, Nat.zero_add, show i+(p.len-i)=p.len by omega] at haGain hbGain
    change p.level p.len - p.level 0 ≤ a.gain + b.gain
    omega

def BestAt (E : V → V → ℤ → Prop) (start : V) (accept : V → Prop) (n : ℕ) (z : ℤ) : Prop :=
  (∃ p : Walk E, p.first = start ∧ accept p.last ∧ p.len = n ∧ p.gain = z) ∧
    ∀ p : Walk E, p.first = start → accept p.last → p.len = n → p.gain ≤ z

/-- Eventual periodicity of an optimal normalized weight. The graph may be reducible. -/
theorem periodic_of_floor [Fintype V] (W H : ℤ) (hW : 0 ≤ W)
    (edge_le : ∀ x y z, E x y z → z ≤ W)
    (nonpos : ∀ c : Walk E, c.last = c.first → c.gain ≤ 0)
    (start : V) (accept : V → Prop) (f : ℕ → ℤ) (startFloor : ℕ)
    (optimal : ∀ n, startFloor ≤ n → BestAt E start accept n (f n))
    (floor : ∀ n, startFloor ≤ n → -H ≤ f n) (P : ℕ)
    (divides : ∀ d, 0 < d → d ≤ Fintype.card V → d ∣ P)
    {n : ℕ} (base : startFloor ≤ n)
    (long : 2 * Fintype.card V * Fintype.card V ≤ n)
    (threshold : (Fintype.card V : ℤ) + Fintype.card V * (((Fintype.card V : ℤ) - 1) * W + H) ≤ n) :
    f (n+P) = f n := by
  have compare (x y : ℕ) (hx : n ≤ x) (hy : n ≤ y)
      (res : ∀ d, 0 < d → d ≤ Fintype.card V → x ≡ y [MOD d]) : f x ≤ f y := by
    obtain ⟨p,hf,hl,hn,hg⟩ := (optimal x (by omega)).1
    have low : -H ≤ p.gain := hg ▸ floor x (by omega)
    obtain ⟨i,hi,hv⟩ := critical_visit W H hW edge_le nonpos p low (by omega)
    obtain ⟨q,hqf,hql,hqn,hqg⟩ := retime nonpos p hi hv y (by omega) (by simpa [hn] using res)
    exact hg ▸ hqg.trans ((optimal y (by omega)).2 q (hqf.trans hf) (hql ▸ hl) hqn)
  have eqmod (d : ℕ) (hd : 0 < d) (hb : d ≤ Fintype.card V) : n ≡ n+P [MOD d] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr (by simpa using divides d hd hb)
  exact le_antisymm (compare _ _ (by omega) le_rfl (fun d hd hb => (eqmod d hd hb).symm))
    (compare _ _ le_rfl (by omega) eqmod)

/-- An initial waiting loop lets an accessible critical circuit supply a
uniform lower bound in every residue class of lengths. -/
theorem waiting_floor (A : ℤ) (hA : 0 ≤ A) (edge_ge : ∀ x y z, E x y z → -A ≤ z)
    (wait access circuit leave : Walk E) (waitAt : wait.first = access.first)
    (waitClosed : wait.last = wait.first) (waitLen : wait.len = 1) (waitGain : wait.gain = -A)
    (inLink : access.last = circuit.first) (closed : circuit.last = circuit.first)
    (outLink : circuit.first = leave.first) (positive : 0 < circuit.len) (zero : circuit.gain = 0)
    (n : ℕ) (hn : access.len + leave.len ≤ n) :
    ∃ p : Walk E, p.first = access.first ∧ p.last = leave.last ∧ p.len = n ∧
      -A * ((access.len : ℤ) + leave.len + circuit.len - 1) ≤ p.gain := by
  let gap := n - (access.len + leave.len)
  let t := gap % circuit.len
  let k := gap / circuit.len
  obtain ⟨w,hwf,hwl,hwn,hwg⟩ := repeat_cycle wait waitClosed t
  obtain ⟨c,hcf,hcl,hcn,hcg⟩ := repeat_cycle circuit closed k
  let a := w.join access (hwl.trans waitAt)
  have ab : a.last = c.first := by simpa [a,hcf] using inLink
  have bc : (a.join c ab).last = leave.first := by simp [hcl,outLink]
  let p := (a.join c ab).join leave bc
  refine ⟨p, ?_, by simp [p], ?_, ?_⟩
  · simpa [p,a,hwf] using waitAt
  · have split : t + circuit.len * k = gap := Nat.mod_add_div _ _
    simp only [p, a, join_len, hwn, hcn, waitLen, Nat.mul_one, Nat.mul_comm k circuit.len]
    dsimp [gap] at split
    omega
  · have gt := le_gain access (-A) edge_ge
    have gl := le_gain leave (-A) edge_ge
    have ht : (t : ℤ) ≤ (circuit.len : ℤ) - 1 := by
      have short : t < circuit.len := Nat.mod_lt _ positive
      omega
    have tw := mul_le_mul_of_nonpos_right ht (neg_nonpos.mpr hA)
    simp only [p, a, join_gain, hwg, hcg, zero, waitGain, mul_zero, add_zero]
    linarith only [gt,gl,tw]

def commonPeriod : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (n+1) (commonPeriod n)

theorem commonPeriod_pos (N : ℕ) : 0 < commonPeriod N := by
  induction N with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos (by omega) ih

theorem dvd_commonPeriod {d N : ℕ} (hd : 0 < d) (hN : d ≤ N) : d ∣ commonPeriod N := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases eq : d = n+1
    · subst d; exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_right _ _)

def cutoff (m N : ℕ) := N + 3*m*N*N*(N-1)

theorem cutoff_long {m N : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ N) :
    2*N*N ≤ cutoff m N ∧ 2*N-2 ≤ cutoff m N := by
  have hpow : 2 ≤ 3*m*(N-1) := calc
    2 ≤ 3*1*1 := by decide
    _ ≤ 3*m*(N-1) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hm) (by omega)
  have h := Nat.mul_le_mul_right (N*N) hpow
  have h1 : 2*N*N ≤ cutoff m N := by unfold cutoff; nlinarith only [h]
  have mult : 2*N*1 ≤ 2*N*N := Nat.mul_le_mul_left (2*N) (by omega)
  have weaker : 2*N-2 ≤ 2*N*N := by omega
  exact ⟨h1,weaker.trans h1⟩

theorem cutoff_weight {m N d A : ℕ} (hN : 1 ≤ N) (hd : d ≤ N) (hA : A ≤ m*d) :
    (N : ℤ) + N * (((N : ℤ)-1) * ((m : ℤ)*d-A) + 3*((N : ℤ)-1)*A) ≤ cutoff m N := by
  have a : (A : ℤ) ≤ (m : ℤ) * d := by exact_mod_cast hA
  have b : (m : ℤ) * d ≤ (m : ℤ) * N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
  have s : (m : ℤ)*d + 2*A ≤ 3*(m : ℤ)*N := by linarith only [a,b]
  have t := mul_le_mul_of_nonneg_left s (show (0 : ℤ) ≤ (N : ℤ)-1 by omega)
  have v := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℤ) N)
  unfold cutoff
  push_cast [Nat.cast_sub hN]
  linarith only [v]

noncomputable def maximum (E : V → V → ℤ → Prop) (start : V) (accept : V → Prop)
    (n : ℕ) : ℤ :=
  sSup {z : ℤ | ∃ p : Walk E, p.first = start ∧ accept p.last ∧ p.len = n ∧ p.gain = z}

theorem maximum_best (W : ℤ) (edge_le : ∀ x y z, E x y z → z ≤ W)
    {start : V} {accept : V → Prop} {n : ℕ} (p : Walk E)
    (hf : p.first = start) (hl : accept p.last) (hn : p.len = n) :
    BestAt E start accept n (maximum E start accept n) := by
  let S : Set ℤ := {z | ∃ q : Walk E, q.first=start ∧ accept q.last ∧ q.len=n ∧ q.gain=z}
  have ne : S.Nonempty := ⟨p.gain,p,hf,hl,hn,rfl⟩
  have bound : BddAbove S := by
    refine ⟨(n : ℤ)*W,?_⟩
    rintro z ⟨q,_,_,hqn,rfl⟩
    simpa only [hqn] using gain_le q W edge_le
  refine ⟨Int.csSup_mem ne bound,?_⟩
  intro q hqf hql hqn
  exact le_csSup bound (show q.gain ∈ S from ⟨q,hqf,hql,hqn,rfl⟩)

/-- Explicit threshold for the optimal normalized gain. Original integer edge
weights are between zero and m. A/d is the maximal mean, so each normalized
weight is between -A and md-A and every short circuit has nonpositive gain. -/
theorem explicit_period [Fintype V] {m d A : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ Fintype.card V)
    (dp : 0 < d) (dn : d ≤ Fintype.card V) (rate : A ≤ m*d)
    (edge_ge : ∀ x y z, E x y z → -(A : ℤ) ≤ z)
    (edge_le : ∀ x y z, E x y z → z ≤ (m : ℤ)*d-A)
    (short : ∀ c : Walk E, c.last = c.first → c.len ≤ Fintype.card V → c.gain ≤ 0)
    (wait access circuit leave : Walk E) (accept : V → Prop) (accepted : accept leave.last)
    (waitAt : wait.first = access.first) (waitClosed : wait.last = wait.first)
    (waitLen : wait.len = 1) (waitGain : wait.gain = -(A : ℤ))
    (inLink : access.last = circuit.first) (closed : circuit.last = circuit.first)
    (outLink : circuit.first = leave.first) (periodLen : circuit.len = d) (zero : circuit.gain = 0)
    (accessLen : access.len < Fintype.card V) (leaveLen : leave.len < Fintype.card V)
    {n : ℕ} (large : cutoff m (Fintype.card V) ≤ n) :
    maximum E access.first accept (n+commonPeriod (Fintype.card V)) =
      maximum E access.first accept n := by
  let N := Fintype.card V
  let H := 3*((N : ℤ)-1)*A
  let W := (m : ℤ)*d-A
  have hW : 0 ≤ W := by dsimp [W]; exact sub_nonneg.mpr (by exact_mod_cast rate)
  have bounds := cutoff_long hm hN
  have path (t : ℕ) (ht : 2*N-2 ≤ t) :
      ∃ p : Walk E, p.first = access.first ∧ p.last = leave.last ∧ p.len=t ∧ -H ≤ p.gain := by
    obtain ⟨p,hf,hl,hn,score⟩ := waiting_floor (A : ℤ) (by positivity) edge_ge
      wait access circuit leave waitAt waitClosed waitLen waitGain inLink closed outLink
      (by omega) zero t (by dsimp [N] at ht; omega)
    have span : (access.len : ℤ) + leave.len + circuit.len - 1 ≤ 3*((N : ℤ)-1) := by dsimp [N]; omega
    have loss := mul_le_mul_of_nonpos_left span (show -(A : ℤ) ≤ 0 by omega)
    refine ⟨p,hf,hl,hn,?_⟩
    dsimp [H]; linarith only [loss,score]
  have opt (t : ℕ) (ht : 2*N-2 ≤ t) : BestAt E access.first accept t (maximum E access.first accept t) := by
    obtain ⟨p,hf,hl,hn,_⟩ := path t ht
    exact maximum_best W edge_le p hf (hl ▸ accepted) hn
  have low (t : ℕ) (ht : 2*N-2 ≤ t) : -H ≤ maximum E access.first accept t := by
    obtain ⟨p,hf,hl,hn,hg⟩ := path t ht
    exact hg.trans ((opt t ht).2 p hf (hl ▸ accepted) hn)
  exact periodic_of_floor W H hW edge_le (closed_nonpositive short) access.first accept
    (maximum E access.first accept) (2*N-2) opt low (commonPeriod N) (fun _ => dvd_commonPeriod)
    (bounds.2.trans large) (bounds.1.trans large)
    ((cutoff_weight (by omega) dn rate).trans (by exact_mod_cast large))


/-- Discard loops to obtain a simple-length route when only the endpoints matter. -/
theorem short_route [Fintype V] (p : Walk E) :
    ∃ q : Walk E, q.first=p.first ∧ q.last=p.last ∧ q.len < Fintype.card V := by
  generalize hn : p.len = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases small : n < Fintype.card V
    · exact ⟨p,rfl,rfl,hn ▸ small⟩
    · obtain ⟨i,j,hij,hj,he,_⟩ := repeat_positions p (Fintype.card V) 1 (by decide) (by simp)
      obtain ⟨q,_,hf,hl,_,_,_,hql,_,_⟩ := cut p hij (by omega) he
      obtain ⟨t,tf,tl,tn⟩ := ih q.len (by omega) q rfl
      exact ⟨t,tf.trans hf,tl.trans hl,tn⟩

def one (x y : V) (z : ℤ) (edge : E x y z) : Walk E where
  len := 1
  vertex i := if i=0 then x else y
  level i := if i=0 then 0 else z
  valid i hi := by
    obtain rfl : i=0 := by omega
    simpa using edge

def scaled (E : V → V → ℤ → Prop) (d A : ℤ) (x y : V) (z : ℤ) : Prop :=
  ∃ w : ℤ, E x y w ∧ z=d*w-A

def regrade (p : Walk E) (d A : ℤ) : Walk (scaled E d A) where
  len := p.len
  vertex := p.vertex
  level i := d * p.level i - A*i
  valid i hi := by
    refine ⟨_,p.valid i hi,?_⟩
    push_cast
    ring

@[simp] theorem regrade_first (p : Walk E) (d A : ℤ) : (p.regrade d A).first = p.first := rfl
@[simp] theorem regrade_last (p : Walk E) (d A : ℤ) : (p.regrade d A).last = p.last := rfl
@[simp] theorem regrade_len (p : Walk E) (d A : ℤ) : (p.regrade d A).len = p.len := rfl
@[simp] theorem regrade_gain (p : Walk E) (d A : ℤ) :
    (p.regrade d A).gain = d*p.gain-A*p.len := by simp [gain,regrade]; ring

theorem ungrade {d A : ℤ} (p : Walk (scaled E d A)) :
    ∃ q : Walk E, q.first=p.first ∧ q.last=p.last ∧ q.len=p.len ∧ p.gain=d*q.gain-A*p.len := by
  classical
  let w (i : ℕ) := if hi : i < p.len then Classical.choose (p.valid i hi) else 0
  have spec (i : ℕ) (hi : i < p.len) :
      E (p.vertex i) (p.vertex (i+1)) (w i) ∧ p.level (i+1)-p.level i=d*w i-A := by
    simpa only [w,dif_pos hi] using Classical.choose_spec (p.valid i hi)
  let q : Walk E := {
    len := p.len
    vertex := p.vertex
    level := fun i => ∑ j ∈ Finset.range i, w j
    valid := by
      intro i hi
      simpa only [Finset.sum_range_succ, add_sub_cancel_left] using (spec i hi).1
  }
  have level (i : ℕ) (hi : i ≤ p.len) :
      p.level i-p.level 0 = d*(∑ j ∈ Finset.range i, w j)-A*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have step := (spec i (by omega)).2
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [prev,step]
  refine ⟨q,rfl,rfl,rfl,?_⟩
  simpa [q,gain] using level p.len le_rfl

theorem max_regrade {d A W : ℤ} (hd : 0 ≤ d) (edge_le : ∀ x y z, E x y z → z ≤ W)
    {start : V} {accept : V → Prop} {n : ℕ} (p : Walk E)
    (hf : p.first=start) (hl : accept p.last) (hn : p.len=n) :
    maximum (scaled E d A) start accept n = d*maximum E start accept n-A*n := by
  have limit : ∀ x y z, scaled E d A x y z → z ≤ d*W-A := by
    rintro x y _ ⟨w,h,rfl⟩
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (edge_le _ _ _ h) hd) _
  have original := maximum_best W edge_le p hf hl hn
  have normalized := maximum_best (d*W-A) limit (p.regrade d A) hf hl hn
  apply le_antisymm
  · obtain ⟨s,sf,sl,sn,sg⟩ := normalized.1
    obtain ⟨q,qf,ql,qn,g⟩ := ungrade s
    have bound := original.2 q (qf.trans sf) (ql ▸ sl) (qn.trans sn)
    rw [← sg,g,sn]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left bound hd) _
  · obtain ⟨q,qf,ql,qn,qg⟩ := original.1
    simpa only [regrade_gain,qn,qg] using normalized.2 (q.regrade d A) qf ql qn

/-- A maximal mean is attained among the finitely many weight-length pairs
of circuits of length at most the number of vertices. -/
theorem maximal_circuit [Fintype V] {m : ℕ} {start : V} (wait : E start start 0)
    (low : ∀ x y z, E x y z → 0 ≤ z) (high : ∀ x y z, E x y z → z ≤ m) :
    ∃ c : Walk E, c.last=c.first ∧ 0<c.len ∧ c.len ≤ Fintype.card V ∧
      0 ≤ c.gain ∧ c.gain ≤ (m : ℤ)*c.len ∧
      ∀ q : Walk E, q.last=q.first → q.len ≤ Fintype.card V →
        (c.len : ℤ)*q.gain ≤ c.gain*q.len := by
  classical
  let N := Fintype.card V
  let feasible (t : ℕ × ℤ) := ∃ q : Walk E, q.last=q.first ∧ q.len=t.1 ∧ q.gain=t.2
  let pairs : Finset (ℕ × ℤ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc (0:ℤ) ((m:ℤ)*N))).filter feasible
  have state : 0 < N := Fintype.card_pos_iff.mpr ⟨start⟩
  have mem (q : Walk E) (closed : q.last=q.first) (pos : 0 < q.len) (len : q.len ≤ N) :
      (q.len,q.gain) ∈ pairs := by
    have ll : 0 ≤ q.gain := by simpa using le_gain q 0 low
    have ub : q.gain ≤ (m:ℤ)*N := by
      have h := mul_le_mul_of_nonneg_right (show (q.len:ℤ) ≤ N by exact_mod_cast len)
        (Nat.cast_nonneg (α:=ℤ) m)
      simpa only [mul_comm (m:ℤ)] using (gain_le q m high).trans h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨pos,len⟩,Finset.mem_Icc.mpr ⟨ll,ub⟩⟩,q,closed,rfl,rfl⟩
  let w := one start start 0 wait
  have oneMem : (w.len,w.gain)∈pairs := mem w (by simp [w,one,last,first]) (by change 0 < 1; decide) state
  let ratio (t : ℕ × ℤ) : ℚ := (t.2:ℚ) / t.1
  obtain ⟨r,hr,top⟩ := Finset.exists_max_image pairs ratio ⟨_,oneMem⟩
  obtain ⟨box,c,closed,clen,cgain⟩ := Finset.mem_filter.mp hr
  obtain ⟨lenBox,gainBox⟩ := Finset.mem_product.mp box
  obtain ⟨positive,bound⟩ := Finset.mem_Icc.mp lenBox
  have pos : 0<c.len := by omega
  have cap : c.len ≤ Fintype.card V := by change c.len ≤ N; omega
  refine ⟨c,closed,pos,cap,by simpa using le_gain c 0 low,?_,?_⟩
  · simpa only [mul_comm (m:ℤ)] using gain_le c m high
  · intro q closedQ boundQ
    by_cases qpos : 0 < q.len
    · have cmp := top (q.len,q.gain) (mem q closedQ qpos boundQ)
      change (q.gain:ℚ)/q.len ≤ (r.2:ℚ)/r.1 at cmp
      rw [← clen,← cgain] at cmp
      have mul := (div_le_div_iff₀ (by exact_mod_cast qpos) (by exact_mod_cast pos)).mp cmp
      rw [mul_comm (q.gain:ℚ)] at mul
      exact_mod_cast mul
    · have eq : q.len=0 := by omega
      simp [gain,eq]

theorem pad_before (wait route : Walk E) (atRoute : wait.first=route.first)
    (closed : wait.last=wait.first) (unit : wait.len=1) (n : ℕ) (long : route.len ≤ n) :
    ∃ p : Walk E, p.first=route.first ∧ p.last=route.last ∧ p.len=n := by
  obtain ⟨q,qf,ql,qn,_⟩ := repeat_cycle wait closed (n-route.len)
  refine ⟨q.join route (ql.trans atRoute),by simp [qf,atRoute],by simp,?_⟩
  simp only [join_len,qn,unit,Nat.mul_one]; omega

/-- With useful vertices, bounded nonnegative integer edge weights and a
zero-weight initial loop, the optimal walk weights have a common rational slope.
Both the period and the onset are explicit functions of the vertex count. -/
theorem finite_graph_formula [Fintype V] {m : ℕ} (hm : 1 ≤ m) (hN : 2 ≤ Fintype.card V)
    (start : V) (accept : V → Prop) (waiting : E start start 0)
    (edge_lo : ∀ x y z, E x y z → 0 ≤ z) (edge_hi : ∀ x y z, E x y z → z ≤ m)
    (useful : ∀ v : V, (∃ p : Walk E, p.first=start ∧ p.last=v) ∧
      (∃ q : Walk E, q.first=v ∧ accept q.last)) :
    ∃ d A : ℕ, 0<d ∧ d ≤ Fintype.card V ∧ A ≤ m*d ∧ d ∣ commonPeriod (Fintype.card V) ∧
      ∀ n, cutoff m (Fintype.card V) ≤ n →
        (d : ℤ) * (maximum E start accept (n+commonPeriod (Fintype.card V)) -
          maximum E start accept n) = (A : ℤ)*commonPeriod (Fintype.card V) := by
  obtain ⟨c,closed,pos,cap,nonneg,gain_le',greatest⟩ := maximal_circuit waiting edge_lo edge_hi
  let A := c.gain.toNat
  have az : (A : ℤ)=c.gain := Int.toNat_of_nonneg nonneg
  have rate : A ≤ m*c.len := by
    exact_mod_cast (show (A : ℤ) ≤ (m : ℤ)*c.len by rw [az]; exact gain_le')
  let G := scaled E c.len A
  have lo : ∀ x y z, G x y z → -(A:ℤ) ≤ z := by
    rintro x y _ ⟨v,ev,rfl⟩
    have prod := mul_nonneg (Nat.cast_nonneg (α:=ℤ) c.len) (edge_lo _ _ _ ev)
    omega
  have hi : ∀ x y z, G x y z → z ≤ (m:ℤ)*c.len-A := by
    rintro x y _ ⟨v,ev,rfl⟩
    have mul := mul_le_mul_of_nonneg_left (edge_hi _ _ _ ev) (Nat.cast_nonneg (α:=ℤ) c.len)
    rw [mul_comm (m:ℤ)]; omega
  have short (p : Walk G) (hc : p.last=p.first) (hp : p.len ≤ Fintype.card V) : p.gain ≤ 0 := by
    obtain ⟨q,qf,ql,qn,qg⟩ := ungrade p
    have bound := greatest q (ql.trans (hc.trans qf.symm)) (qn ▸ hp)
    rw [qg,← qn,az]; omega
  obtain ⟨a0,a0f,a0l⟩ := (useful c.first).1
  obtain ⟨b0,b0f,b0l⟩ := (useful c.first).2
  obtain ⟨a,af0,al0,acap⟩ := short_route a0
  obtain ⟨b,bf0,bl0,bcap⟩ := short_route b0
  have af := af0.trans a0f
  have al := al0.trans a0l
  have bf := bf0.trans b0f
  have bl : accept b.last := bl0 ▸ b0l
  let wait := one start start 0 waiting
  have wf : wait.first=start := rfl
  have wl : wait.last=wait.first := by simp [wait,one,last,first]
  have wn : wait.len=1 := rfl
  have wg : wait.gain=0 := by simp [wait,one,gain]
  let route := a.join b (al.trans bf.symm)
  have normalize (t : ℕ) (ht : cutoff m (Fintype.card V) ≤ t) :
      maximum G start accept t = (c.len:ℤ)*maximum E start accept t-(A:ℤ)*t := by
    have long := (cutoff_long hm hN).2.trans ht
    have routeLen : route.len ≤ t := by change a.len+b.len ≤ t; omega
    obtain ⟨p,pf,pl,pn⟩ := pad_before wait route (by simp [route,wf,af]) wl wn t routeLen
    exact max_regrade (Nat.cast_nonneg _) edge_hi p (by simpa [route,af] using pf)
      (by simpa [pl,route] using bl) pn
  refine ⟨c.len,A,pos,cap,rate,dvd_commonPeriod pos cap,?_⟩
  intro n hn
  have eq := explicit_period (E:=G) hm hN pos cap rate lo hi short
    (wait.regrade c.len A) (a.regrade c.len A) (c.regrade c.len A) (b.regrade c.len A)
    accept bl (by simp [wf,af]) wl wn (by simp [wg,wn]) al closed bf.symm rfl
    (by rw [regrade_gain,az,mul_comm]; omega) acap bcap hn
  simp only [regrade_first,af] at eq
  rw [normalize _ (by omega),normalize _ hn,Nat.cast_add] at eq
  linarith only [eq]

/-- Every eventual period of an already periodic tail holds from the same onset. -/
theorem period_starts_by {S : Type*} (f : ℕ → S) {B P b p : ℕ} (pos : 0<P)
    (first : ∀ n, B ≤ n → f (n+P)=f n) (later : ∀ n, b ≤ n → f (n+p)=f n)
    {n : ℕ} (hn : B ≤ n) : f (n+p)=f n := by
  have it (m : ℕ) (hm : B ≤ m) (k : ℕ) : f (m+k*P)=f m := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,first _ (by omega),ih]
  have large : b ≤ n+b*P := by
    have h := Nat.mul_le_mul_left b pos
    omega
  calc
    f (n+p) = f ((n+p)+b*P) := (it _ (by omega) b).symm
    _ = f ((n+b*P)+p) := by congr 1; omega
    _ = f (n+b*P) := later _ large
    _ = f n := it _ hn b

end Walk
end StripWalks
