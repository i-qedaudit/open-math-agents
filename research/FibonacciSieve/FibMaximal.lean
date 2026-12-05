import FibClass

namespace FibSieve

/-- The class at t is maximal among individual forbidden progressions. -/
def maximal (t : ℕ) : Prop := 3 ≤ t ∧ ∀ a, 3 ≤ a → included a t → a=t

/-- Explicit index families of the maximal classes, for t at least three. -/
def basis (t : ℕ) : Prop := t.Prime ∨ (∃ e, 2 ≤ e ∧ t=2^e) ∨
    (∃ p, p.Prime ∧ 5 ≤ p ∧ t=2*p) ∨
    ∃ p q, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ p%4=3 ∧ q%4=3 ∧ t=p*q

private theorem factor_composite {n : ℕ} (hn : 2 ≤ n) (np : ¬n.Prime) :
    ∃ p m, p.Prime ∧ 2 ≤ m ∧ n=p*m := by
  let p := n.minFac
  have prime := Nat.minFac_prime (by omega : n≠1)
  obtain ⟨m,e⟩ := Nat.minFac_dvd n
  refine ⟨p,m,prime,?_,e⟩
  by_contra! small
  have pos : m ≠ 0 := by rintro rfl; simp at e; omega
  have one : m=1 := by omega
  have equal : n=n.minFac := by simpa [one] using e
  exact np (equal ▸ prime)

private theorem eq_one_of_multiplier {t a q : ℕ} (hm : maximal t) (ha : 3 ≤ a)
    (e : t=a*q) (res : q ≡ 1 [MOD period a]) : q=1 := by
  have equal := hm.2 a ha ((inclusion ha hm.1).mpr ⟨q,e,res⟩)
  have same : a*q=a*1 := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) same

private theorem eq_one_of_mod_four {t a q : ℕ} (hm : maximal t) (ha : 3 ≤ a)
    (e : t=a*q) (res : q%4=1) : q=1 := by
  apply eq_one_of_multiplier hm ha e
  unfold period
  split_ifs <;> unfold Nat.ModEq <;> omega

private theorem factor_large {t d : ℕ} (odd : Odd t) (nt : ¬3 ∣ t) (h : d ∣ t) (hd : 2 ≤ d) :
    5 ≤ d := by
  have od := Nat.odd_iff.mp (odd.of_dvd_nat h)
  by_contra! small
  have eq : d=3 := by omega
  exact nt (eq ▸ h)

private theorem odd_maximal {t : ℕ} (hm : maximal t) (odd : Odd t) (no3 : ¬3 ∣ t)
    (np : ¬t.Prime) : basis t := by
  obtain ⟨p,b,hp,b2,eq⟩ := factor_composite (by have := hm.1; omega) np
  have pd : p ∣ t := ⟨b,eq⟩
  have bd : b ∣ t := ⟨p,by simpa [Nat.mul_comm] using eq⟩
  have bigp := factor_large odd no3 pd hp.two_le
  have bigb := factor_large odd no3 bd b2
  have op := Nat.odd_iff.mp (odd.of_dvd_nat pd)
  have ob := Nat.odd_iff.mp (odd.of_dvd_nat bd)
  have p3 : p%4=3 := by
    by_contra! ne
    have := eq_one_of_mod_four hm (a:=b) (q:=p) (by omega) (by simpa [mul_comm] using eq) (by omega)
    omega
  have b3 : b%4=3 := by
    by_contra! ne
    have := eq_one_of_mod_four hm (by omega : 3 ≤ p) eq (by omega)
    omega
  by_cases pb : b.Prime
  · exact Or.inr (Or.inr (Or.inr ⟨p,b,hp,pb,bigp,bigb,p3,b3,eq⟩))
  obtain ⟨r,c,pr,c2,split⟩ := factor_composite b2 pb
  have rd : r ∣ t := (show r ∣ b from ⟨c,split⟩).trans bd
  have cd : c ∣ t := (show c ∣ b from ⟨r,by simpa [mul_comm] using split⟩).trans bd
  have bigc := factor_large odd no3 cd c2
  have or' := Nat.odd_iff.mp (odd.of_dvd_nat rd)
  by_cases r1 : r%4=1
  · have eq' : t=(p*c)*r := by rw [eq,split]; ac_rfl
    have := eq_one_of_mod_four hm (by nlinarith : 3 ≤ p*c) eq' r1
    have := pr.two_le
    omega
  · have r3 : r%4=3 := by omega
    have res : (p*r)%4=1 := by rw [Nat.mul_mod,p3,r3]
    have eq' : t=c*(p*r) := by rw [eq,split]; ac_rfl
    have := eq_one_of_mod_four hm (by omega : 3 ≤ c) eq' res
    have := pr.two_le
    nlinarith

private theorem even_maximal {t : ℕ} (hm : maximal t) (ev : 2 ∣ t) (no3 : ¬3 ∣ t) : basis t := by
  have ht := hm.1
  obtain ⟨k,m,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t≠0)
  have om := Nat.odd_iff.mp odd
  have kpos : 0 < k := by
    by_contra! ne
    have z : k=0 := by omega
    rw [z,pow_zero,one_mul] at eq
    omega
  by_cases k1 : k=1
  · have e : t=2*m := by simpa [k1] using eq
    have big : 5 ≤ m := by
      have nt : ¬m=3 := by rintro rfl; exact no3 (by omega)
      omega
    by_cases pm : m.Prime
    · exact Or.inr (Or.inr (Or.inl ⟨m,pm,big,e⟩))
    obtain ⟨p,c,hp,hc,me⟩ := factor_composite (by omega) pm
    have oc := Nat.odd_iff.mp (odd.of_dvd_nat (show c ∣ m from ⟨p,by simpa [mul_comm] using me⟩))
    have a4 : 4 ≤ 2*p := by have := hp.two_le; omega
    have q1 := eq_one_of_multiplier hm (a:=2*p) (q:=c) (by omega)
      (by rw [e,me,mul_assoc]) (by
        rw [period,if_neg (by omega),if_pos (dvd_mul_right 2 p)]
        exact oc)
    omega
  · have a4 : 4 ≤ 2^k := (pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) (by omega : 2≤k))
    have step : 2 ∣ 2^k := dvd_pow_self _ kpos.ne'
    have m1 := eq_one_of_multiplier hm (by omega : 3 ≤ 2^k) eq (by
      rw [period,if_neg (by omega),if_pos step]
      exact om)
    exact Or.inr (Or.inl ⟨k,by omega,by simpa [m1] using eq⟩)

theorem maximal_basis {t : ℕ} (hm : maximal t) : basis t := by
  by_cases p : t.Prime
  · exact Or.inl p
  by_cases div : 3 ∣ t
  · obtain ⟨q,eq⟩ := div
    have one := eq_one_of_multiplier hm (a:=3) (by decide) eq (by change q%1=1%1; omega)
    have e : t=3 := by omega
    exact Or.inl (e ▸ Nat.prime_three)
  by_cases ev : 2 ∣ t
  · exact even_maximal hm ev div
  · exact odd_maximal hm (Nat.odd_iff.mpr (by omega)) div p

private theorem prime_pair_factors {p r a q : ℕ} (pp : p.Prime) (pr : r.Prime)
    (e : p*r=a*q) : q=1 ∨ q=p ∨ q=r ∨ a=1 := by
  have dv : p ∣ a*q := e ▸ dvd_mul_right _ _
  rcases pp.dvd_mul.mp dv with pa|pq
  · obtain ⟨j,rfl⟩ := pa
    have same : p*r=p*(j*q) := by simpa [mul_assoc] using e
    have one := Nat.eq_of_mul_eq_mul_left pp.pos same
    have qr : q ∣ r := ⟨j,by simpa [mul_comm] using one⟩
    exact (Nat.dvd_prime pr).mp qr |>.elim Or.inl (fun eq => Or.inr (Or.inr (Or.inl eq)))
  · obtain ⟨j,rfl⟩ := pq
    have same : p*r=p*(a*j) := by rw [e]; ac_rfl
    have one := Nat.eq_of_mul_eq_mul_left pp.pos same
    have ar : a ∣ r := ⟨j,one⟩
    rcases (Nat.dvd_prime pr).mp ar with small|big
    · exact Or.inr (Or.inr (Or.inr small))
    · have j1 : j=1 := Nat.eq_of_mul_eq_mul_left pr.pos (by simpa [big] using one.symm : r*j=r*1)
      exact Or.inr (Or.inl (by simp [j1]))

private theorem odd_multiplier {a q : ℕ} (ne : a ≠ 3) (res : q ≡ 1 [MOD period a]) : q%2=1 := by
  unfold period at res
  rw [if_neg ne] at res
  split_ifs at res <;> unfold Nat.ModEq at res <;> omega

theorem basis_maximal {t : ℕ} (ht : 3 ≤ t) (h : basis t) : maximal t := by
  refine ⟨ht,?_⟩
  intro a ha inc
  obtain ⟨q,e,res⟩ := (inclusion ha ht).mp inc
  have ad : a ∣ t := ⟨q,e⟩
  rcases h with p | ⟨k,hk,et⟩ | ⟨p,hp,hb,et⟩ | ⟨p,r,pp,pr,bp,br,p3,r3,et⟩
  · exact ((Nat.dvd_prime p).mp ad).resolve_left (by omega)
  · rw [et] at e ad ⊢
    have ne : a ≠ 3 := by
      rintro rfl
      have := Nat.prime_three.dvd_of_dvd_pow ad
      omega
    have oq := odd_multiplier ne res
    have qd : q ∣ 2^k := ⟨a,by simpa [mul_comm] using e⟩
    obtain ⟨j,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp qd
    have j0 : j=0 := by
      by_contra! nz
      have dv : 2 ∣ q := eq ▸ dvd_pow_self 2 nz
      omega
    simp [eq,j0] at e
    exact e.symm
  · rw [et] at e ad ⊢
    have ne : a≠3 := by
      rintro rfl
      rcases Nat.prime_three.dvd_mul.mp ad with bad|bad
      · omega
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp bad
        omega
    have odd := odd_multiplier ne res
    rcases prime_pair_factors Nat.prime_two hp e with h1|h2|hp'|hA
    · simpa [h1] using e.symm
    · omega
    · rw [hp'] at e
      have := Nat.eq_of_mul_eq_mul_right hp.pos e
      omega
    · omega
  · rw [et] at e ad ⊢
    have no3 : ¬3 ∣ p*r := by
      intro d
      rcases Nat.prime_three.dvd_mul.mp d with H|H
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp H
        omega
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp H
        omega
    have na : a≠3 := fun eq => no3 (eq ▸ ad)
    have evena : ¬2 ∣ a := by
      intro dv
      rcases Nat.prime_two.dvd_mul.mp (dv.trans ad) with H|H <;> omega
    rw [period,if_neg na,if_neg evena] at res
    change q%4=1 at res
    rcases prime_pair_factors pp pr e with h1|h2|h3|hA
    · simpa [h1] using e.symm
    all_goals omega

theorem maximal_iff {t : ℕ} (ht : 3 ≤ t) : maximal t ↔ basis t := ⟨maximal_basis,basis_maximal ht⟩

theorem covered_by_maximal {t : ℕ} (ht : 3 ≤ t) : ∃ a, maximal a ∧ included a t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases max : maximal t
    · exact ⟨t,max,fun _ h => h⟩
    have fail : ∃ a, 3 ≤ a ∧ included a t ∧ a ≠ t := by simpa [maximal,ht] using max
    obtain ⟨a,ha,inc,neq⟩ := fail
    obtain ⟨q,e,_⟩ := (inclusion ha ht).mp inc
    have le := Nat.le_of_dvd (by omega : 0<t) (show a ∣ t from ⟨q,e⟩)
    obtain ⟨d,md,inc'⟩ := ih a (by omega) ha
    exact ⟨d,md,fun x hx => inc' x (inc x hx)⟩

theorem survives_basis (x : ℕ) : survives x ↔ ∀ t, 3 ≤ t → basis t → ¬hit t x := by
  constructor
  · exact fun h t ht _ => h t ht
  · intro h t ht bad
    obtain ⟨a,ma,inc⟩ := covered_by_maximal ht
    exact h a ma.1 (maximal_basis ma) (inc x bad)

end FibSieve
