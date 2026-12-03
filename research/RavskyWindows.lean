import OMAStatements.S_mse_447334

/-! Coprime pairs in two backward intervals, as defined by Alex Ravsky in
Mathematics Stack Exchange question 447334. The finite criteria use the
original definitions of Good and d. Offsets below run forward from the
left endpoint of an interval. -/
namespace RavskyWindows

open OMA.S_mse_447334 Finset

def Block (a b h : ℕ) : Prop :=
  ∀ i j : Fin h, ¬ (a+i.val).Coprime (b+j.val)

private theorem good_large {n : ℕ} (np : 0 < n) : Good n n := by
  intro t ht
  exact ⟨1,t,by decide,by omega,by omega,np,by omega,le_rfl,by simp⟩

private theorem good_mono {n e f : ℕ} (h : Good n e) (le : e ≤ f) : Good n f := by
  intro t ht
  obtain ⟨a,b,ap,bp,la,ra,lb,rb,c⟩ := h t ht
  exact ⟨a,b,ap,bp,by omega,ra,by omega,rb,c⟩

theorem d_le_iff {n e : ℕ} (np : 0 < n) : d n ≤ e ↔ Good n e := by
  have ex : ({k : ℕ | Good n k} : Set ℕ).Nonempty := ⟨n,good_large np⟩
  exact ⟨fun le => good_mono (Nat.sInf_mem ex) le, fun h => Nat.sInf_le h⟩

/-- Failure at width e is equivalent to a hidden square of side e+1 with
the prescribed first interval. -/
theorem bad_iff {a e : ℕ} (ap : 0<a) :
    e < d (a+e) ↔ ∃ b ≥ a, Block a b (e+1) := by
  rw [← not_le,d_le_iff (by omega)]
  constructor
  · intro bad
    unfold Good at bad
    push Not at bad
    obtain ⟨t,at',none⟩ := bad
    refine ⟨t-e,by omega,?_⟩
    intro i j
    exact none (a+i.val) (t-e+j.val) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · rintro ⟨b,ba,block⟩ good
    obtain ⟨p,q,_,_,lp,rp,lq,rq,cop⟩ := good (b+e) (by omega)
    let i : Fin (e+1) := ⟨p-a,by omega⟩
    let j : Fin (e+1) := ⟨q-b,by omega⟩
    have fail := block i j
    change ¬(a+(p-a)).Coprime (b+(q-b)) at fail
    exact fail (by simpa [show a+(p-a)=p by omega,show b+(q-b)=q by omega] using cop)

/-- The search in the second coordinate is periodic. -/
def period (a h : ℕ) := ∏ i ∈ range h, (a+i)

private theorem period_pos {a : ℕ} (ap : 0<a) (h : ℕ) : 0<period a h :=
  prod_pos (fun _ _ => by omega)

private theorem change_second {a b c h : ℕ} (eq : Nat.ModEq (period a h) b c) :
    Block a b h ↔ Block a c h := by
  have each (i j : Fin h) : Nat.ModEq (a+i.val) (b+j.val) (c+j.val) :=
    (eq.of_dvd (dvd_prod_of_mem (fun k => a+k) (mem_range.mpr i.isLt))).add_right _
  have gcd_eq (i j : Fin h) := (each i j).gcd_eq
  simp only [Block,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm (a+_) _,gcd_eq]

theorem finite_test {a e : ℕ} (ap : 0<a) :
    e < d (a+e) ↔ ∃ b < period a (e+1), Block a b (e+1) := by
  rw [bad_iff ap]
  let m := period a (e+1)
  have mp : 0 < m := period_pos ap _
  constructor
  · rintro ⟨b,_,hb⟩
    exact ⟨b%m,Nat.mod_lt _ mp,(change_second (Nat.mod_modEq b m)).mpr hb⟩
  · rintro ⟨b,_,hb⟩
    have eq : Nat.ModEq m (b+a*m) b := by simp [Nat.ModEq]
    exact ⟨b+a*m,by have := Nat.le_mul_of_pos_right a mp; omega,(change_second eq).mpr hb⟩

/-- If every row has one distinct large prime for each column, the second
interval can be placed arbitrarily far away. -/
theorem block_of_large_factors {a h : ℕ}
    (room : ∀ i : Fin h, h ≤ ((a+i.val).primeFactors.filter (fun p => h ≤ p)).card)
    (B : ℕ) : ∃ b > B, Block a b h := by
  classical
  let available (i : Fin h) := (a+i.val).primeFactors.filter (fun p => h ≤ p)
  have enough (i : Fin h) : Nonempty (Fin h ↪ available i) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa [available] using room i)
  let choose (i : Fin h) := Classical.choice (enough i)
  let label (v : Fin h × Fin h) : ℕ := choose v.1 v.2
  have spec (v : Fin h × Fin h) : (label v).Prime ∧ label v ∣ a+v.1.val ∧ h ≤ label v := by
    obtain ⟨hp,ge⟩ := mem_filter.mp (choose v.1 v.2).property
    exact ⟨Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,ge⟩
  have inj : Function.Injective label := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    have left := spec (i,j)
    have right := spec (i',j')
    have congr := left.2.1.modEq_zero_nat.trans (eq ▸ right.2.1.zero_modEq_nat)
    have ii : i=i' := Fin.ext ((Nat.ModEq.add_left_cancel' a congr).eq_of_lt_of_lt
      (i.isLt.trans_le left.2.2) (i'.isLt.trans_le left.2.2))
    subst i'
    exact Prod.ext rfl ((choose i).injective (Subtype.ext eq))
  let res (v : Fin h × Fin h) := label v-v.2.val
  have cp : Set.Pairwise (univ : Finset (Fin h × Fin h))
      (fun v w => (label v).Coprime (label w)) :=
    fun v _ w _ vw => (Nat.coprime_primes (spec v).1 (spec w).1).mpr (fun s => vw (inj s))
  let sol := Nat.chineseRemainderOfFinset res label univ (fun v _ => (spec v).1.ne_zero) cp
  let m := ∏ v, label v
  have mp : 0 < m := prod_pos fun v _ => (spec v).1.pos
  refine ⟨sol.val+(B+1)*m,by have := Nat.le_mul_of_pos_right (B+1) mp; omega,?_⟩
  intro i j
  let v := (i,j)
  have dv : label v ∣ m := dvd_prod_of_mem label (mem_univ v)
  have shift := (sol.property v (mem_univ v)).add
    ((dv.trans (dvd_mul_left m (B+1))).modEq_zero_nat)
  have eq : Nat.ModEq (label v) (sol.val+(B+1)*m) (res v) := by simpa using shift
  have rem : res v+j.val=label v := Nat.sub_add_cancel (j.isLt.le.trans (spec v).2.2)
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨label v,(spec v).1,(spec v).2.1,
    Nat.modEq_zero_iff_dvd.mp ((eq.add_right _).trans (by rw [rem]; exact dvd_rfl.modEq_zero_nat))⟩

theorem d_ge_of_large_factors {a e : ℕ} (ap : 0<a)
    (room : ∀ i : Fin (e+1), e+1 ≤ ((a+i.val).primeFactors.filter (fun p => e+1 ≤ p)).card) :
    e < d (a+e) := by
  obtain ⟨b,hb,h⟩ := block_of_large_factors room a
  exact (bad_iff ap).mpr ⟨b,hb.le,h⟩

end RavskyWindows
