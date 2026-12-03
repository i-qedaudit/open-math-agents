import FormalConjectures.OEIS.«37274»

/-!
# Decimal home-prime trajectories

The third iterate is always coprime to ten, apart from the fixed points 2 and 5.
The seed 10 attains the bound. Sorted decimal prime partitions describe all proper
predecessors. We certify the complete basins of 211, 773, 1129 and 3517.

Problem and published trajectories: https://oeis.org/A037274 .
-/

namespace HomePrimeStability
open OeisA37274

private theorem last_form {α : Type*} (xs : List α) (h : xs ≠ []) :
    ∃ ys p, xs = ys ++ [p] := by
  cases xs using List.reverseRecOn with
  | nil => exact (h rfl).elim
  | append_singleton ys p => exact ⟨ys, p, rfl⟩

private theorem last_prime {n : ℕ} (hn : 2 ≤ n) :
    ∃ xs p, n.primeFactorsList = xs ++ [p] ∧ p.Prime ∧ p ∣ n ∧
      (∀ q ∈ xs, q.Prime ∧ q ≤ p ∧ q ∣ n) ∧ n = xs.prod * p := by
  have hnz : n ≠ 0 := by omega
  obtain ⟨xs, p, hf⟩ := last_form n.primeFactorsList (fun h => by
    have := (Nat.primeFactorsList_eq_nil n).mp h
    omega)
  have hp : p ∈ n.primeFactorsList := by simp [hf]
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  rw [hf, List.pairwise_append] at hs
  refine ⟨xs, p, hf, Nat.prime_of_mem_primeFactorsList hp,
    Nat.dvd_of_mem_primeFactorsList hp, ?_, ?_⟩
  · intro q hq
    have hm : q ∈ n.primeFactorsList := by simp [hf, hq]
    exact ⟨Nat.prime_of_mem_primeFactorsList hm, hs.2.2 q hq p (by simp),
      Nat.dvd_of_mem_primeFactorsList hm⟩
  · simpa [hf] using (Nat.prod_primeFactorsList hnz).symm

private theorem unit_iff (n : ℕ) : n.Coprime 10 ↔ n % 2 ≠ 0 ∧ n % 5 ≠ 0 := by
  change n.Coprime (2 * 5) ↔ _
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (n := n) (m := 2),
    Nat.coprime_comm (n := n) (m := 5), Nat.prime_two.coprime_iff_not_dvd,
    (by decide : Nat.Prime 5).coprime_iff_not_dvd]
  omega

private theorem app_last (a p : ℕ) : ∃ t, decimalAppend a p = 10*t + p := by
  have hlen : 0 < decimalDigitCount p := by
    by_cases h : p = 0
    · simp [h, decimalDigitCount]
    · simp [decimalDigitCount, h, Nat.length_digits 10 p (by decide) h]
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlen)
  exact ⟨a*10^e, by simp only [decimalAppend, he, pow_succ]; ring⟩

private theorem unit_of_last {xs : List ℕ} {n p : ℕ}
    (hf : n.primeFactorsList = xs ++ [p]) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    (primeFactorSplice n).Coprime 10 := by
  have h2' : ¬ 2 ∣ p := fun h => h2 ((Nat.dvd_prime_two_le hp (by decide)).mp h).symm
  have h5' : ¬ 5 ∣ p := fun h => h5 ((Nat.dvd_prime_two_le hp (by decide)).mp h).symm
  obtain ⟨t, ht⟩ := app_last (xs.foldl decimalAppend 0) p
  rw [unit_iff, primeFactorSplice, hf, List.foldl_append]
  change decimalAppend _ p % 2 ≠ 0 ∧ decimalAppend _ p % 5 ≠ 0
  rw [ht]
  omega

theorem unit_forward {n : ℕ} (hn : 2 ≤ n) (hu : n.Coprime 10) :
    (primeFactorSplice n).Coprime 10 := by
  obtain ⟨xs,p,hf,hp,hd,_,_⟩ := last_prime hn
  have hu' := (unit_iff n).mp hu
  apply unit_of_last hf hp <;> rintro rfl <;> omega

theorem splice_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ≤ primeFactorSplice n := by
  obtain ⟨xs,p,hf,hp,_,_,_⟩ := last_prime hn
  have h := hp.two_le
  simp only [primeFactorSplice, hf, List.foldl_append, List.foldl_cons, List.foldl_nil,
    decimalAppend]
  omega

private theorem digit2 (a : ℕ) : decimalAppend a 2 = 10*a+2 := by
  have h : 10 ^ decimalDigitCount 2 = 10 := by decide
  simp [decimalAppend, h, Nat.mul_comm]
private theorem digit3 (a : ℕ) : decimalAppend a 3 = 10*a+3 := by
  have h : 10 ^ decimalDigitCount 3 = 10 := by decide
  simp [decimalAppend, h, Nat.mul_comm]
private theorem digit5 (a : ℕ) : decimalAppend a 5 = 10*a+5 := by
  have h : 10 ^ decimalDigitCount 5 = 10 := by decide
  simp [decimalAppend, h, Nat.mul_comm]

private theorem fold_two_le {xs : List ℕ} (hne : xs ≠ []) (hp : ∀ q ∈ xs, 2 ≤ q) :
    2 ≤ xs.foldl decimalAppend 0 := by
  obtain ⟨ys,p,rfl⟩ := last_form xs hne
  have h := hp p (by simp)
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, decimalAppend]
  omega

private theorem small_prime {p : ℕ} (hp : p.Prime) (h : p ≤ 5) : p=2 ∨ p=3 ∨ p=5 := by
  interval_cases p <;> first | decide | norm_num at hp

private theorem word235 (xs : List ℕ) (h : ∀ q ∈ xs, q=2 ∨ q=3 ∨ q=5) :
    let a := xs.foldl decimalAppend 0
    (a%5=0 ∨ a%5=2 ∨ a%5=3) ∧ a%25 ≠ 12 := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton ys p ih =>
    have hf := ih (fun q hq => h q (by simp [hq]))
    dsimp only at hf ⊢
    rcases h p (by simp) with rfl | rfl | rfl <;>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, digit2, digit3, digit5] <;> omega

private theorem word2 (xs : List ℕ) (h : ∀ q ∈ xs, q=2) :
    xs.foldl decimalAppend 0 % 2 = 0 := by
  cases xs using List.reverseRecOn with
  | nil => decide
  | append_singleton ys p =>
    obtain rfl := h p (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, digit2]
    omega

private theorem word35 (xs : List ℕ) (h : ∀ q ∈ xs, q=3 ∨ q=5) :
    let a := xs.foldl decimalAppend 0
    (a%5=0 ∨ a%5=3) ∧ a%3=(5*xs.count 5)%3 := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton ys p ih =>
    have hf := ih (fun q hq => h q (by simp [hq]))
    dsimp only at hf ⊢
    rcases h p (by simp) with rfl | rfl <;>
      simp [List.foldl_append, digit3, digit5, List.count_append] <;> omega

private theorem count_fives (xs : List ℕ) : 5 ^ xs.count 5 ∣ xs.prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    by_cases h : p = 5
    · subst p
      simpa [List.count_cons, pow_succ, Nat.mul_comm] using Nat.mul_dvd_mul_left 5 ih
    · simpa [List.count_cons, h, Ne.symm h] using dvd_mul_of_dvd_right ih p

private theorem splice_last {n p : ℕ} {xs : List ℕ} (hf : n.primeFactorsList = xs ++ [p]) :
    primeFactorSplice n = decimalAppend (xs.foldl decimalAppend 0) p := by
  simp [primeFactorSplice, hf, List.foldl_append]

private theorem first_step {n : ℕ} (hn : 2 ≤ n) (hn2 : n ≠ 2) (hn5 : n ≠ 5) :
    let s := primeFactorSplice n
    s.Coprime 10 ∨ (2 < s ∧ s%4=2 ∧ s%5≠0) ∨ (5 < s ∧ s%2=1 ∧ s%125≠0) := by
  dsimp only
  obtain ⟨xs,p,hf,hp,_,hl,he⟩ := last_prime hn
  by_cases h2 : p = 2
  · subst p
    have hxs : xs ≠ [] := by rintro rfl; simp at he; omega
    have hlow := fold_two_le hxs (fun q hq => (hl q hq).1.two_le)
    have hw := word2 xs (fun q hq => by
      have := (hl q hq).1.two_le
      have := (hl q hq).2.1
      omega)
    right; left
    rw [splice_last hf, digit2]
    omega
  by_cases h5 : p = 5
  · subst p
    have hxs : xs ≠ [] := by rintro rfl; simp at he; omega
    have hlow := fold_two_le hxs (fun q hq => (hl q hq).1.two_le)
    have hw := word235 xs (fun q hq => small_prime (hl q hq).1 (hl q hq).2.1)
    dsimp only at hw
    right; right
    rw [splice_last hf, digit5]
    omega
  exact Or.inl (unit_of_last hf hp h2 h5)

private theorem after_twos {n : ℕ} (hn : 2 < n) (h4 : n%4=2) (h5 : n%5≠0) :
    (primeFactorSplice n).Coprime 10 := by
  obtain ⟨xs,p,hf,hp,hd,hl,he⟩ := last_prime hn.le
  apply unit_of_last hf hp
  · rintro rfl
    cases xs with
    | nil => simp at he; omega
    | cons a as =>
      have h := hl a (by simp)
      have ha := h.1.two_le
      obtain rfl : a = 2 := by omega
      simp only [List.prod_cons] at he
      omega
  · rintro rfl
    omega

private theorem after_fives {n : ℕ} (hn : 5 < n) (h2 : n%2=1) (h125 : n%125≠0) :
    let t := primeFactorSplice n
    t.Coprime 10 ∨ (5 < t ∧ t%2=1 ∧ t%3≠0 ∧ t%25≠0) := by
  dsimp only
  obtain ⟨xs,p,hf,hp,hd,hl,he⟩ := last_prime (show 2 ≤ n by omega)
  have hp2 : p ≠ 2 := by rintro rfl; omega
  by_cases hp5 : p = 5
  · subst p
    have hxs : xs ≠ [] := by rintro rfl; simp at he; omega
    have hlow := fold_two_le hxs (fun q hq => (hl q hq).1.two_le)
    have hw := word35 xs (fun q hq => by
      have hq' := hl q hq
      rcases small_prime hq'.1 hq'.2.1 with rfl | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr h)
    dsimp only at hw
    have hcount : xs.count 5 ≤ 1 := by
      by_contra! h
      have hdvd : 5^2 ∣ 5^(xs.count 5) := Nat.pow_dvd_pow 5 (by omega)
      obtain ⟨k,hk⟩ : 25 ∣ xs.prod := hdvd.trans (count_fives xs)
      omega
    right
    rw [splice_last hf, digit5]
    omega
  exact Or.inl (unit_of_last hf hp hp2 hp5)

private theorem after_odd_fives {n : ℕ} (hn : 5 < n) (h2 : n%2=1) (h3 : n%3≠0)
    (h25 : n%25≠0) : (primeFactorSplice n).Coprime 10 := by
  obtain ⟨xs,p,hf,hp,hd,hl,he⟩ := last_prime (show 2 ≤ n by omega)
  apply unit_of_last hf hp
  · rintro rfl
    omega
  · rintro rfl
    cases xs with
    | nil => simp at he; omega
    | cons a as =>
      have ha := hl a (by simp)
      rcases small_prime ha.1 ha.2.1 with rfl | rfl | rfl <;> simp only [List.prod_cons] at he <;>
        omega

/-- Except for the fixed primes 2 and 5, the third splice is relatively prime to ten. -/
theorem third_splice_unit {n : ℕ} (hn : 2 ≤ n) (hn2 : n ≠ 2) (hn5 : n ≠ 5) :
    ((primeFactorSplice^[3]) n).Coprime 10 := by
  change (primeFactorSplice (primeFactorSplice (primeFactorSplice n))).Coprime 10
  have h1 := splice_two_le hn
  have h2 := splice_two_le h1
  rcases first_step hn hn2 hn5 with hu | ⟨h,h4,h5⟩ | ⟨h,hodd,h125⟩
  · exact unit_forward h2 (unit_forward h1 hu)
  · exact unit_forward h2 (after_twos h h4 h5)
  · rcases after_fives h hodd h125 with hu | ⟨h',ho,h3,h25⟩
    · exact unit_forward h2 hu
    · exact after_odd_fives h' ho h3 h25

theorem iterate_two_le {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    2 ≤ (primeFactorSplice^[j]) n := by
  induction j with
  | zero => exact hn
  | succ j ih => exact (Function.iterate_succ_apply' primeFactorSplice j n) ▸ splice_two_le ih

/-- Every later iterate stays in the same four invertible residue classes modulo ten. -/
theorem unit_from_three {n j : ℕ} (hn : 2 ≤ n) (hn2 : n ≠ 2) (hn5 : n ≠ 5) (hj : 3 ≤ j) :
    ((primeFactorSplice^[j]) n).Coprime 10 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k with
  | zero => exact third_splice_unit hn hn2 hn5
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact unit_forward (iterate_two_le hn _) ih

/-- The seed 10 needs all three steps, through 25 and 55 to 511. -/
theorem three_steps_necessary :
    primeFactorSplice 10 = 25 ∧ (primeFactorSplice^[2]) 10 = 55 ∧
    (primeFactorSplice^[3]) 10 = 511 ∧ ¬ ((primeFactorSplice^[2]) 10).Coprime 10 := by
  decide +kernel

end HomePrimeStability

namespace HomePrimeStability
open OeisA37274

-- uses note #585554
-- The decimal radix inequality and fold lower bound are from the earlier growth proof.
private lemma lt_digitRadix (n : ℕ) : n < 10 ^ decimalDigitCount n := by
  by_cases h : n = 0
  · simp [h, decimalDigitCount]
  · simpa [decimalDigitCount, h] using
      (Nat.lt_base_pow_length_digits (b := 10) (m := n) (by decide))

private lemma fold_lower (xs : List ℕ) (a : ℕ) :
    a * xs.prod ≤ xs.foldl decimalAppend a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have h : a * x ≤ decimalAppend a x :=
      (Nat.mul_le_mul_left a (lt_digitRadix x).le).trans (Nat.le_add_right _ _)
    simpa only [List.foldl_cons, List.prod_cons, ← Nat.mul_assoc] using
      (Nat.mul_le_mul_right xs.prod h).trans (ih (decimalAppend a x))

theorem strict_predecessor {f : List ℕ} (hlen : 2 ≤ f.length) (hp : ∀ p ∈ f, Nat.Prime p) :
    f.prod < f.foldl decimalAppend 0 := by
  obtain _ | ⟨a, f⟩ := f
  · simp at hlen
  obtain _ | ⟨b, xs⟩ := f
  · simp at hlen
  have ha := (hp a (by simp)).pos
  have hpos := List.prod_pos (fun q (hq : q ∈ xs) => (hp q (by simp [hq])).pos)
  have hlt : a*b < decimalAppend a b := by
    have hl := Nat.mul_lt_mul_of_pos_left (lt_digitRadix b) ha
    unfold decimalAppend
    omega
  have hz (u : ℕ) : decimalAppend 0 u = u := by simp [decimalAppend]
  simpa only [List.prod_cons, List.foldl_cons, hz, ← Nat.mul_assoc] using
    (Nat.mul_lt_mul_of_pos_right hlt hpos).trans_le (fold_lower xs (decimalAppend a b))

theorem nondecreasing {n : ℕ} (hn : 2 ≤ n) : n ≤ primeFactorSplice n := by
  have hprod := Nat.prod_primeFactorsList (n:=n) (by omega)
  cases he : n.primeFactorsList with
  | nil => simp [he] at hprod; omega
  | cons p ps =>
    have hz : decimalAppend 0 p = p := by simp [decimalAppend]
    rw [primeFactorSplice, he, List.foldl_cons, hz]
    rw [← hprod, he, List.prod_cons]
    exact fold_lower ps p

theorem splice_of_prime_blocks {f : List ℕ} (hs : f.SortedLE) (hp : ∀ p ∈ f, Nat.Prime p) :
    primeFactorSplice f.prod = f.foldl decimalAppend 0 := by
  have hf := (Nat.primeFactorsList_unique (n:=f.prod) (l:=f) rfl hp).symm.eq_of_sortedLE
    (Nat.primeFactorsList_sorted _) hs
  simp only [primeFactorSplice, hf]

/-- All proper inverse images arise uniquely as ordered decimal prime-block partitions
whose block product is the proposed predecessor. -/
theorem proper_predecessor_iff {m n : ℕ} (hm : 2 ≤ m) :
    (primeFactorSplice m = n ∧ m < n) ↔
    ∃ f : List ℕ, 2 ≤ f.length ∧ f.SortedLE ∧ (∀ p ∈ f, Nat.Prime p) ∧
      f.prod = m ∧ f.foldl decimalAppend 0 = n := by
  constructor
  · rintro ⟨he,hlt⟩
    have hprod := Nat.prod_primeFactorsList (n:=m) (by omega)
    refine ⟨m.primeFactorsList, ?_, Nat.primeFactorsList_sorted _, fun _ h =>
      Nat.prime_of_mem_primeFactorsList h, hprod, he⟩
    cases h : m.primeFactorsList with
    | nil => simp [h] at hprod; omega
    | cons p ps =>
      cases ps with
      | nil =>
        simp [h] at hprod
        simp [primeFactorSplice, h, decimalAppend] at he
        omega
      | cons q qs => simp
  · rintro ⟨f,hl,hs,hp,rfl,rfl⟩
    exact ⟨splice_of_prime_blocks hs hp, strict_predecessor hl hp⟩

theorem reaches_iff_next (n : ℕ) : ReachesPrime n ↔ ReachesPrime (primeFactorSplice n) := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero =>
      change n.Prime at h
      exact ⟨0, by simpa only [Function.iterate_zero_apply, primeFactorSplice_prime h] using h⟩
    | succ k => exact ⟨k, h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,h⟩

theorem reaches_iff_on_orbit (n j : ℕ) : ReachesPrime n ↔ ReachesPrime ((primeFactorSplice^[j]) n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (reaches_iff_next _)

theorem block_prod_two_le {f : List ℕ} (hl : 2 ≤ f.length) (hp : ∀ q ∈ f, Nat.Prime q) :
    2 ≤ f.prod := by
  cases f with
  | nil => simp at hl
  | cons p ps =>
    have h := (hp p (by simp)).two_le
    have hpos := List.prod_pos (fun q (hq : q ∈ ps) => (hp q (by simp [hq])).pos)
    simpa only [List.prod_cons] using h.trans (Nat.le_mul_of_pos_right p hpos)

theorem block_prod_coprime {f : List ℕ} {b : ℕ} (h : ∀ p ∈ f, Nat.Coprime p b) :
    f.prod.Coprime b := by
  induction f with
  | nil => simp
  | cons p ps ih =>
    simpa only [List.prod_cons, Nat.coprime_mul_iff_left] using
      And.intro (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem coprime_thirty (n : ℕ) : n.Coprime 30 ↔ n.Coprime 10 ∧ ¬3 ∣ n := by
  change n.Coprime (10 * 3) ↔ _
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (n:=n) (m:=3),
    Nat.prime_three.coprime_iff_not_dvd]

end HomePrimeStability

namespace HomePrimeStability
open OeisA37274

/-- Finite closure under predecessors and a common terminal iterate certify an entire basin,
including the exclusion of all starts above the terminal prime. -/
theorem complete_basin {p K : ℕ} {seeds : List ℕ} (hp : p ∈ seeds)
    (hsmall : seeds.all (fun x => decide (x ≤ p)) = true)
    (hclose : ∀ x : Fin (p+1), 2 ≤ (x:ℕ) → primeFactorSplice x ∈ seeds → (x:ℕ) ∈ seeds)
    (hiterate : seeds.all (fun x => decide ((primeFactorSplice^[K]) x=p)) = true)
    (n : ℕ) (hn : 2 ≤ n) : (∃ k, (primeFactorSplice^[k]) n = p) ↔ n ∈ seeds := by
  constructor
  · rintro ⟨k,hk⟩
    induction k generalizing n with
    | zero =>
      change n = p at hk
      simpa only [hk] using hp
    | succ k ih =>
      have hm := ih (primeFactorSplice n) (splice_two_le hn) hk
      have hs : primeFactorSplice n ≤ p :=
        of_decide_eq_true ((List.all_eq_true.mp hsmall) _ hm)
      have hn' := nondecreasing hn
      exact hclose ⟨n,by omega⟩ hn hm
  · intro h
    exact ⟨K,of_decide_eq_true ((List.all_eq_true.mp hiterate) _ h)⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem basin_211 (n : ℕ) (hn : 2 ≤ n) :
    (∃ k, (primeFactorSplice^[k]) n = 211) ↔ n ∈ [4,22,211] := by
  apply complete_basin (K:=2) (by decide) (by decide) _ (by decide +kernel) n hn
  decide +kernel

theorem basin_773 (n : ℕ) (hn : 2 ≤ n) :
    (∃ k, (primeFactorSplice^[k]) n = 773) ↔ n ∈ [10,25,55,511,773] := by
  apply complete_basin (K:=4) (by decide) (by decide) _ (by decide +kernel) n hn
  decide +kernel

theorem basin_1129 (n : ℕ) (hn : 2 ≤ n) :
    (∃ k, (primeFactorSplice^[k]) n = 1129) ↔ n ∈ [15,35,57,319,1129] := by
  apply complete_basin (K:=4) (by decide) (by decide) _ (by decide +kernel) n hn
  decide +kernel

theorem basin_3517 (n : ℕ) (hn : 2 ≤ n) :
    (∃ k, (primeFactorSplice^[k]) n = 3517) ↔ n ∈ [50,255,3517] := by
  apply complete_basin (K:=2) (by decide) (by decide) _ (by decide +kernel) n hn
  decide +kernel

end HomePrimeStability

#print axioms HomePrimeStability.third_splice_unit
#print axioms HomePrimeStability.unit_from_three
#print axioms HomePrimeStability.three_steps_necessary
#print axioms HomePrimeStability.proper_predecessor_iff
#print axioms HomePrimeStability.reaches_iff_on_orbit
#print axioms HomePrimeStability.complete_basin
#print axioms HomePrimeStability.basin_211
#print axioms HomePrimeStability.basin_773
#print axioms HomePrimeStability.basin_1129
#print axioms HomePrimeStability.basin_3517
