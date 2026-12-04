import NineTable

/-! Close the base-nine cycle and check its least period and its primitive proper digit counts. -/
namespace NineOrbit
open LiftCore LiftBags LiftRegular NineTable

@[simp] theorem first_count (p q r s c : ℕ) : (profile p q r s c).count (1:ℤ)=p := by
  simp [profile,Multiset.count_nsmul]

private theorem proper_profile {p q r s c : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (cop : ∀ d : ℕ, d ∣ p → d ∣ q → d ∣ r → d ∣ s → d ∣ c → d=1) : properCore 8 (profile p q r s c) := by
  constructor
  · intro j hj ji
    interval_cases j <;> simpa [profile,Multiset.count_nsmul]
  · intro d divs
    apply cop d
    · simpa [profile,Multiset.count_nsmul] using divs 1 (by decide) (by decide)
    · simpa [profile,Multiset.count_nsmul] using divs 2 (by decide) (by decide)
    · simpa [profile,Multiset.count_nsmul] using divs 3 (by decide) (by decide)
    · simpa [profile,Multiset.count_nsmul] using divs 4 (by decide) (by decide)
    · simpa [profile,Multiset.count_nsmul] using divs 8 (by decide) (by decide)

private theorem proper_first {q : ℕ} (hq : 0 < q) : properCore 8 (first q) := by
  apply proper_profile <;> try omega
  intro d dp dq _ _ _
  exact Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd dp dq)

private theorem proper_second {q : ℕ} (hq : 0 < q) : properCore 8 (second q) := by
  apply proper_profile <;> try omega
  intro d dp dq _ _ _
  exact Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd dp dq)

private theorem proper_scale {q i : ℕ} (bound : 2^i≤q) : properCore 8 (scale q (2^i)) := by
  have pos : 0 < 2^i := by positivity
  apply proper_profile <;> try omega
  intro d _ dp _ _ dc
  have dt : d ∣ 32*(2^i) := by
    rw [show 32*(2^i)=16*(2*2^i) by ring]
    exact dvd_mul_of_dvd_right dp _
  have both := dvd_add dt dc
  rw [show 32*(2^i)+(32*q+1-32*2^i)=32*q+1 by omega] at both
  rw [← pow_succ'] at dp
  have prime : Nat.Coprime 2 (32*q+1) := Nat.coprime_two_left.mpr ⟨16*q,by omega⟩
  exact Nat.eq_one_of_dvd_one (by simpa only [(prime.pow_left (i+1)).gcd_eq_one] using Nat.dvd_gcd dp both)

private theorem proper_fourth {q : ℕ} (hq : 0 < q) : properCore 8 (fourth q) := by
  apply proper_profile <;> try omega
  intro d dp _ _ _ dc
  have prime : Nat.Coprime 2 (4*q-1) := Nat.coprime_two_left.mpr ⟨2*q-1,by omega⟩
  exact Nat.eq_one_of_dvd_one (by simpa only [prime.gcd_eq_one] using Nat.dvd_gcd dp dc)

private theorem proper_fifth {q : ℕ} (hq : 0 < q) : properCore 8 (fifth q) := by
  apply proper_profile <;> try omega
  intro d _ _ _ _ dc
  exact Nat.eq_one_of_dvd_one dc

/-- After three entry transitions the scale parameter doubles, followed by two closing transitions. -/
theorem cycle (h : ℕ) :
    let x := fifth (2^h)
    (∀ i, ready 8 ((advance 8)^[i] x) ∧ properCore 8 ((advance 8)^[i] x)) ∧
      Function.IsPeriodicPt (advance 8) (h+5) x ∧ Function.minimalPeriod (advance 8) x=h+5 := by
  let q := 2^h
  let x := fifth q
  let f := advance 8
  have pos : 0 < q := by dsimp [q]; positivity
  have at1 : f^[1] x=first q := (fifth_next q pos).2
  have at2 : f^[2] x=second q := by
    rw [show 2=1+1 by decide,Function.iterate_succ_apply',at1]
    exact (first_next q pos).2
  have atScale (i : ℕ) (le : i≤h) : f^[i+3] x=scale q (2^i) := by
    induction i with
    | zero =>
      change f^[2+1] x=scale q 1
      rw [Function.iterate_succ_apply',at2]
      exact (second_next q pos).2
    | succ i ih =>
      have bound : 2*2^i≤q := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) le
      rw [show i+1+3=(i+3)+1 by omega,Function.iterate_succ_apply',ih (by omega),pow_succ']
      exact (scale_next (by positivity) bound).2
  have at4 : f^[h+4] x=fourth q := by
    rw [show h+4=(h+3)+1 by omega,Function.iterate_succ_apply',atScale h (le_refl _)]
    exact (scale_last q pos).2
  have ret : Function.IsPeriodicPt f (h+5) x := by
    change f^[h+4+1] x=x
    rw [Function.iterate_succ_apply',at4]
    exact (fourth_next q pos).2
  have short (i : ℕ) (lt : i<h+5) :
      ready 8 (f^[i] x) ∧ properCore 8 (f^[i] x) ∧ (0 < i → (f^[i] x).count (1:ℤ)≠3) := by
    by_cases z : i=0
    · subst i
      exact ⟨(fifth_next q pos).1,proper_fifth pos,by omega⟩
    by_cases a : i=1
    · rw [a,at1]
      exact ⟨(first_next q pos).1,proper_first pos,by simp [first]⟩
    by_cases b : i=2
    · rw [b,at2]
      exact ⟨(second_next q pos).1,proper_second pos,by simp [second]⟩
    by_cases d : i=h+4
    · rw [d,at4]
      exact ⟨(fourth_next q pos).1,proper_fourth pos,by simp [fourth]⟩
    let j := i-3
    have eq : i=j+3 := by dsimp [j]; omega
    have jh : j≤h := by omega
    rw [eq,atScale j jh]
    have bnd : 2^j≤q := Nat.pow_le_pow_right (by decide) jh
    have safe : ready 8 (scale q (2^j)) := by
      by_cases last : j=h
      · exact last ▸ (scale_last q pos).1
      · have nxt : 2*2^j≤q := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact (scale_next (by positivity) nxt).1
    exact ⟨safe,proper_scale bnd,fun _ => by simp only [scale,first_count]; omega⟩
  refine ⟨fun i => ?_,ret,?_⟩
  · change ready 8 (f^[i] x) ∧ properCore 8 (f^[i] x)
    rw [← ret.iterate_mod_apply i]
    have hs := short (i%(h+5)) (Nat.mod_lt _ (by omega))
    exact ⟨hs.1,hs.2.1⟩
  · apply Nat.le_antisymm (ret.minimalPeriod_le (by omega))
    by_contra! lt
    let i := Function.minimalPeriod f x
    have ip : 0 < i := ret.minimalPeriod_pos (by omega)
    have back : f^[i] x=x := Function.isPeriodicPt_minimalPeriod _ _
    have different := (short i lt).2.2 ip
    rw [back] at different
    exact different (first_count ..)

end NineOrbit
