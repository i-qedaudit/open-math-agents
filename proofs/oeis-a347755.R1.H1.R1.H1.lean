import OMAReductions.R_oeis_a347755_R1_H1_R1
import Mathlib

/-! Permutation of A347113. The proof follows Alper Ferudun (November 2026),
https://oeis.org/A347113/a347113_1.txt, after Sloane and Gerbicz (November 2021). -/
namespace Olson
open OMA.S_oeis_a347755 OMA.R_oeis_a347755_R1 Filter

noncomputable def b (n : ℕ) := (terms n).headD 0

theorem b_succ (n : ℕ) : b (n+1)=next (terms n) := rfl

theorem mem_terms (v n : ℕ) : v ∈ terms n ↔ ∃ i ≤ n, b i=v := by
  induction n with
  | zero => simp [terms,b,eq_comm]
  | succ n ih =>
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i,hi,rfl⟩)
      · exact ⟨n+1,le_rfl,h.symm⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨i,by omega,rfl⟩

theorem b_injective : Function.Injective b := by
  have sep {m n : ℕ} (h : m<n) : b m ≠ b n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    intro he
    apply (next_cand _ (head_pos k)).2.1
    exact (mem_terms _ k).2 ⟨m,by omega,he⟩
  intro m n h
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact False.elim (sep hmn h)
  · exact hmn
  · exact False.elim (sep hmn h.symm)

theorem eventually_large (m : ℕ) : ∃ N, ∀ n≥N, m<b n :=
  eventually_atTop.1 <| (tendsto_atTop.1 b_injective.nat_tendsto_atTop) (m+1)

theorem candidate_bound (n c : ℕ) (hc : 0<c) (hu : c ∉ terms n) (hn : c≠b n+1)
    (hg : 1<Nat.gcd c (b n+1)) : b (n+1) ≤ c :=
  Nat.sInf_le (s := {k : ℕ | 0<k ∧ k∉terms n ∧ k≠b n+1 ∧ 1<Nat.gcd k (b n+1)})
    ⟨hc,hu,hn,hg⟩

theorem common_factor_gcd {p a j : ℕ} (hp : 1<p) (ha : 0<a) (hpa : p∣a) (hpj : p∣j) :
    1<Nat.gcd a j :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left j ha) (Nat.dvd_gcd hpa hpj))

theorem recurring_multiple {p c : ℕ} (hp : 1<p) (hc : 0<c) (hpc : p∣c)
    (hf : ∀ N, ∃ n≥N, p∣b n+1) : ∃ i, b i=c := by
  by_contra h
  obtain ⟨N,hN⟩ := eventually_large c
  obtain ⟨n,hn,hd⟩ := hf N
  have hu : c∉terms n := fun hm => by
    obtain ⟨i,_,hi⟩ := (mem_terms _ _).1 hm
    exact h ⟨i,hi⟩
  have hbig := hN n hn
  have hnext := candidate_bound n c hc hu (by omega) (common_factor_gcd hp hc hpc hd)
  exact (not_lt_of_ge hnext) (hN (n+1) (by omega))

theorem no_infinite_prime_chain (j : ℕ → ℕ) (N : ℕ) (hp : ∀ n≥N, (j n).Prime)
    (ho : Odd (j N)) (hn : ∀ n≥N, j (n+1)=2*j n+1) : False := by
  let p := j N
  have hprime : p.Prime := hp N le_rfl
  have hgt := hprime.one_lt
  have form (t : ℕ) : j (N+t)+1=2^t*(p+1) := by
    induction t with
    | zero => simp [p]
    | succ t ih =>
      rw [← Nat.add_assoc, hn _ (by omega), pow_succ]
      nlinarith only [ih]
  let s := p.totient
  have hs : 0<s := Nat.totient_pos.2 hprime.pos
  have cop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.2 (by
    intro hdiv
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hdiv))
  have heu : 2^s%p=1 := Nat.pow_totient_mod_eq_one hgt cop
  let k := 2^s/p
  have he : 2^s=p*k+1 := by
    have ht := Nat.mod_add_div (2^s) p
    rw [heu] at ht
    dsimp [k]; omega
  have hd : p ∣ j (N+s) := ⟨2^s+k,by nlinarith only [form s,he]⟩
  have hpow : 1<2^s := one_lt_pow₀ (by decide) (by omega)
  have hbig : p<j (N+s) := by
    have hh := Nat.mul_le_mul_right (p+1) (show 2≤2^s by omega)
    nlinarith only [hh,form s,hgt]
  rcases (Nat.dvd_prime (hp _ (by omega))).1 hd with h | h <;> omega

theorem odd_often : ∀ N, ∃ n≥N, Odd (b n) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨N,hn⟩ := h
  let M := (terms N).sum
  have odd_small {v : ℕ} (hv : Odd v) {i : ℕ} (hi : b i=v) : v≤M := by
    by_cases eq : N ≤ i
    · exact False.elim ((hn i eq) (by rwa [hi]))
    · exact List.le_sum_of_mem ((mem_terms _ _).2 ⟨i,by omega,hi⟩)
  have odd_unused {v : ℕ} (hv : Odd v) (hbig : M<v) (n : ℕ) : v∉terms n := by
    intro hm
    obtain ⟨i,_,hi⟩ := (mem_terms _ _).1 hm
    exact (not_lt_of_ge (odd_small hv hi)) hbig
  let j := fun i => b i+1
  have oddj (n : ℕ) (h : N≤n) : Odd (j n) :=
    Nat.odd_add_one.2 (hn n h)
  have cutoff (p : ℕ) : ∃ A, ∀ n≥A, p.Prime → Odd p → ¬p∣j n := by
    by_cases ph : p.Prime ∧ Odd p
    · by_contra hc
      push Not at hc
      let v := p*(2*M+1)
      have hodd : Odd v := ph.2.mul ⟨M,rfl⟩
      have hp0 := ph.1.pos
      have hv0 : 0<v := Nat.mul_pos hp0 (by omega)
      have hvbig : M<v := by
        dsimp [v]
        have := Nat.le_mul_of_pos_left (2*M+1) hp0
        omega
      obtain ⟨i,hi⟩ := recurring_multiple ph.1.one_lt hv0 (dvd_mul_right p _)
        (fun A => by obtain ⟨n,hn,_,_,hh⟩ := hc A; exact ⟨n,hn,hh⟩)
      exact (not_lt_of_ge (odd_small hodd hi)) hvbig
    · exact ⟨0, fun _ _ hp ho => False.elim (ph ⟨hp,ho⟩)⟩
  choose A hA using cutoff
  let T := max N ((Finset.range (M+1)).sup A)
  have hN : N≤T := le_max_left _ _
  have large (n : ℕ) (ht : T≤n) (p : ℕ) (hp : p.Prime) (hd : p∣j n) : M<p := by
    by_contra h
    have hs : p ∈ Finset.range (M+1) := Finset.mem_range.2 (by omega)
    have hnA : A p ≤ n :=
      (Finset.le_sup (f := A) hs).trans ((le_max_right _ _).trans ht)
    have hodd : Odd p := by
      rcases hp.eq_two_or_odd with rfl | hh
      · exact False.elim ((Nat.not_even_iff_odd.2 (oddj n (hN.trans ht))) (even_iff_two_dvd.2 hd))
      · exact Nat.odd_iff.2 hh
    exact hA p n hnA hp hodd hd
  have next_data (n : ℕ) : 0<b (n+1) ∧ b (n+1) ≠ j n ∧ 1<Nat.gcd (b (n+1)) (j n) := by
    obtain ⟨h,_,hh,hhh⟩ := next_cand (terms n) (head_pos n)
    exact ⟨h,hh,hhh⟩
  have prime (n : ℕ) (ht : T≤n) : (j n).Prime := by
    by_contra np
    have hval : 1<j n := Nat.succ_lt_succ (head_pos n)
    let p := (j n).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p∣j n := Nat.minFac_dvd _
    have hodd : Odd p := by
      rcases hp.eq_two_or_odd with h2 | hh
      · rw [h2] at hd
        exact False.elim ((Nat.not_even_iff_odd.2 (oddj n (hN.trans ht))) (even_iff_two_dvd.2 hd))
      · exact Nat.odd_iff.2 hh
    have plt : p<j n := (Nat.not_prime_iff_minFac_lt hval).1 np
    have hg := common_factor_gcd hp.one_lt hp.pos (dvd_refl p) hd
    have cap : b (n+1)≤p := candidate_bound n p hp.pos (odd_unused hodd (large n ht p hp hd) n) plt.ne hg
    have data := next_data n
    obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt data.2.2)
    have hlow : p≤b (n+1) := (Nat.minFac_le_of_dvd hq.two_le
      (hqg.trans (Nat.gcd_dvd_right _ _))).trans (Nat.le_of_dvd data.1 (hqg.trans (Nat.gcd_dvd_left _ _)))
    exact hn (n+1) (by omega) ((le_antisymm cap hlow).symm ▸ hodd)
  have chain (n : ℕ) (ht : T≤n) : j (n+1)=2*j n+1 := by
    have hp := prime n ht
    have jodd := oddj n (hN.trans ht)
    have jbig := large n ht _ hp (dvd_refl _)
    have h3 : Odd (3*j n) := (by decide : Odd 3).mul jodd
    have jb := hp.one_lt
    have pos := hp.pos
    have hu := odd_unused h3 (show M<3*j n by omega) n
    have hcap : b (n+1) ≤ 3*j n := candidate_bound n _ (by omega) hu (by change 3*j n ≠ j n; omega)
      (common_factor_gcd jb (by omega) (dvd_mul_left _ _) (dvd_refl _))
    have data := next_data n
    have hd : j n ∣ b (n+1) := by
      rcases Nat.coprime_or_dvd_of_prime hp (b (n+1)) with hh | hh
      · have hg := hh.symm.gcd_eq_one
        omega
      · exact hh
    obtain ⟨t,ht'⟩ := hd
    have three : t≤3 := Nat.le_of_mul_le_mul_left (by simpa [ht',Nat.mul_comm] using hcap) pos
    interval_cases t
    · simp [ht'] at data
    · simp [ht'] at data
    · change b (n+1)+1=2*j n+1
      rw [ht',Nat.mul_comm]
    · exact False.elim (hn (n+1) (by omega) (by simpa [ht',Nat.mul_comm] using h3))
  exact no_infinite_prime_chain j T prime (oddj T hN) chain

theorem even_occurs {c : ℕ} (hc : 0<c) (he : Even c) : ∃ i, b i=c :=
  recurring_multiple (p := 2) (by decide) hc (even_iff_two_dvd.1 he) (fun N => by
    obtain ⟨n,hn,ho⟩ := odd_often N
    exact ⟨n,hn,even_iff_two_dvd.1 (Odd.add_one ho)⟩)

theorem odd_prime_recurs {p : ℕ} (hp : p.Prime) (ho : Odd p) (N : ℕ) :
    ∃ i≥N, p∣b i+1 := by
  let M := (terms N).sum
  let w := p*(2*(M+1)+1)
  have hw : Odd w := ho.mul ⟨M+1,rfl⟩
  have hb : M+1 < w := by
    have := Nat.le_mul_of_pos_left (2*(M+1)+1) hp.pos
    dsimp [w]; omega
  let v := w-1
  have hplus : v+1=w := by dsimp [v]; omega
  have he : Even v := by obtain ⟨t,ht⟩ := hw; exact ⟨t,by dsimp [v]; omega⟩
  obtain ⟨i,hi⟩ := even_occurs (c := v) (by omega) he
  refine ⟨i,?_,?_⟩
  · by_contra h
    have hem : v∈terms N := (mem_terms _ _).2 ⟨i,by omega,hi⟩
    have hsmall : v≤M := List.le_sum_of_mem hem
    omega
  · rw [hi,hplus]
    exact dvd_mul_right p _

theorem every_positive {c : ℕ} (hc : 0<c) : ∃ i, b i=c := by
  by_cases h : c=1
  · exact ⟨0,h.symm⟩
  let p := c.minFac
  have hp : p.Prime := Nat.minFac_prime h
  have hd : p∣c := Nat.minFac_dvd _
  rcases hp.eq_two_or_odd with hh | ho
  · rw [hh] at hd
    exact even_occurs hc (even_iff_two_dvd.2 hd)
  · exact recurring_multiple hp.one_lt hc hd (odd_prime_recurs hp (Nat.odd_iff.2 ho))

end Olson

theorem OMA.solution : OMA.R_oeis_a347755_R1_H1_R1.H1 := by
  intro c hc
  obtain ⟨i,hi⟩ := Olson.every_positive hc
  exact ⟨i,(Olson.mem_terms c i).2 ⟨i,le_rfl,hi⟩⟩
