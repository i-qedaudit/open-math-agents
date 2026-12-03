import KaprekarCycles

/-! Periods of decimal Kaprekar iteration from two finite orbit windows. -/

namespace DecimalWindows

def lengths : Finset ℕ := {1, 2, 3, 4, 5, 7, 8, 14}

theorem divisor_mem {p r : ℕ} (h : p ∣ r) (hr : r ∈ lengths) : p ∈ lengths := by
  have br : 0 < r ∧ r < 15 := by
    simp [lengths] at hr
    omega
  have bp : p < 15 := lt_of_le_of_lt (Nat.le_of_dvd br.1 h) br.2
  have table : ∀ p r : Fin 15, p.val ∣ r.val → r.val ∈ lengths → p.val ∈ lengths := by decide
  exact table ⟨p,bp⟩ ⟨r,br.2⟩ h hr

variable {S : Type*} {f : S → S}

def seen (f : S → S) (v : S) (l : ℕ) : Prop :=
  ∃ i r : ℕ, r ∈ lengths ∧ i+r ≤ l ∧ f^[r] (f^[i] v) = f^[i] v

/-- The two finite linear-arithmetic assertions verified on the normalized paired digit counts. -/
structure Windows (f : S → S) (valid : S → Prop) (center third : S → ℕ) : Prop where
  constant : ∀ v, (∀ j ≤ 25, valid (f^[j] v)) →
    (∀ j ≤ 25, center (f^[j] v) = center v) →
    third (f^[11] v) ≤ third (f^[10] v) → seen f v 25
  varying : ∀ v, (∀ j ≤ 28, valid (f^[j] v)) →
    center v < center (f v) →
    (∀ j ≤ 28, center v ≤ center (f^[j] v)) → seen f v 28

private theorem minimum_exit {c : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (period : Function.Periodic c n) (h : ¬ ∀ i, c i = c 0) :
    ∃ m, (∀ i, c m ≤ c i) ∧ c m < c (m+1) := by
  obtain ⟨u,_,small⟩ := (Finset.range n).exists_min_image c ⟨0,Finset.mem_range.mpr hn⟩
  have least (i : ℕ) : c u ≤ c i := by
    rw [← period.map_mod_nat i]
    exact small _ (Finset.mem_range.mpr (Nat.mod_lt _ hn))
  by_contra! fail
  have keep : ∀ j, c (u+j) = c u := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hh : ∀ i, c (u+j) ≤ c i := fun i => ih ▸ least i
      have bound := fail (u+j) hh
      have low := least (u+j+1)
      change c (u+j+1) = c u
      omega
  have all (i : ℕ) : c i = c u := by
    have hbound : u ≤ i+u*n := by
      have mul := Nat.le_mul_of_pos_right u hn
      omega
    have v := keep (i+u*n-u)
    rw [show u+(i+u*n-u)=i+u*n by omega] at v
    have cyc : c (i+u*n) = c i := by simpa using period.nat_mul u i
    exact cyc.symm.trans v
  exact h (fun i => (all i).trans (all 0).symm)

/-- Every normalized periodic point has one of the eight stated least periods. -/
theorem complete {valid : S → Prop} {center third : S → ℕ}
    (checks : Windows f valid center third) {x : S} {n : ℕ}
    (hn : 0 < n) (cyc : Function.IsPeriodicPt f n x)
    (ok : ∀ j, valid (f^[j] x)) : Function.minimalPeriod f x ∈ lengths := by
  let o (j : ℕ) := f^[j] x
  have shift (a j : ℕ) : f^[j] (o a) = o (a+j) := by
    simp [o, Nat.add_comm a j, Function.iterate_add_apply]
  have periodic : Function.Periodic o n := by
    intro i
    change f^[i+n] x = f^[i] x
    rw [Function.iterate_add_apply,cyc.eq]
  have mem : x ∈ Function.periodicPts f := ⟨n,hn,cyc⟩
  have finish {a L : ℕ} (r : seen f (o a) L) : Function.minimalPeriod f x ∈ lengths := by
    obtain ⟨i,q,hq,_,eq⟩ := r
    have pt : Function.IsPeriodicPt f q (o (a+i)) := by
      rw [← shift]
      exact eq
    have dvd := pt.minimalPeriod_dvd
    change Function.minimalPeriod f (f^[a+i] x) ∣ q at dvd
    rw [Function.minimalPeriod_apply_iterate mem] at dvd
    exact divisor_mem dvd hq
  have oks (a j : ℕ) : valid (f^[j] (o a)) := shift a j ▸ ok (a+j)
  by_cases h : ∀ i, center (o i) = center (o 0)
  · obtain ⟨u,_,big⟩ := (Finset.range n).exists_max_image (fun i => third (o i))
        ⟨0,Finset.mem_range.mpr hn⟩
    have peak (i : ℕ) : third (o i) ≤ third (o u) := by
      rw [← periodic.map_mod_nat i]
      exact big _ (Finset.mem_range.mpr (Nat.mod_lt _ hn))
    let a := u+10*n-10
    have ha : a+10=u+10*n := by
      have b := Nat.le_mul_of_pos_right 10 hn
      dsimp [a]
      omega
    apply finish (a:=a) (L:=25)
    apply checks.constant (o a) (fun j _ => oks a j)
    · intro j _
      rw [shift]
      exact (h _).trans (h a).symm
    · have reset : o (u+10*n) = o u := by simpa using periodic.nat_mul 10 u
      rw [shift, shift, ha, reset]
      exact peak _
  · let c (i : ℕ) := center (o i)
    have pc : Function.Periodic c n := fun i => congrArg center (periodic i)
    obtain ⟨m,low,inc⟩ := minimum_exit hn pc h
    apply finish (a:=m) (L:=28)
    apply checks.varying (o m) (fun j _ => oks m j)
    · simpa only [c, ← shift m 1, Function.iterate_one] using inc
    · intro j _
      rw [shift]
      exact low _

theorem all_attained (p : ℕ) (h : p ∈ lengths) :
    ∃ x : ℕ, Function.minimalPeriod (KaprekarDigits.step 10) x = p := by
  simp [lengths] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,DecimalCycles.period_0⟩
  · exact ⟨_,DecimalCycles.period_53955⟩
  · exact ⟨_,DecimalCycles.period_64308654⟩
  · exact ⟨_,DecimalCycles.period_61974⟩
  · exact ⟨_,DecimalCycles.period_86420987532⟩
  · exact ⟨_,DecimalCycles.seven_exact 0⟩
  · exact ⟨_,DecimalCycles.period_7509843⟩
  · exact ⟨_,DecimalCycles.period_753098643⟩

end DecimalWindows
