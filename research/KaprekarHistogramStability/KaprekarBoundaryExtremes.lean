import KaprekarBoundaryKernel

/-! Factorizations that place all excess in a single slot. -/
namespace KaprekarBoundaryExtremes
open Finset KaprekarMultiplicityKernels KaprekarBoundaryKernel

def spikes : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => ∅
  | a+1, v => insert (v::List.replicate a 1) ((spikes a v).image (1::·))

theorem spike_count {v : ℕ} (hv : 2≤v) (a : ℕ) : (spikes a v).card=a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have no : v::List.replicate a 1 ∉ (spikes a v).image (1::·) := by
      rintro h
      obtain ⟨_,_,eq⟩ := mem_image.mp h
      have := (List.cons.inj eq).1
      omega
    rw [spikes,card_insert_of_notMem no,Finset.card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2),ih]

theorem ones_of_prod_one (xs : List ℕ) (p : xs.prod=1) : xs=List.replicate xs.length 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one := Nat.eq_one_of_mul_eq_one_right (show x*xs.prod=1 from p)
    have tail := Nat.eq_one_of_mul_eq_one_left (show x*xs.prod=1 from p)
    simpa only [List.length_cons,List.replicate_succ] using congrArg₂ List.cons one (ih tail)

private theorem mem_extreme (a v : ℕ) (xs : List ℕ) :
    xs∈extreme a v ↔ xs.length=a ∧ (∀ x∈xs,0<x) ∧ xs.prod=v ∧ excess xs+1=v := by
  simp only [extreme,mem_filter,mem_tuples]; tauto

theorem classify {v : ℕ} (hv : 2≤v) (a : ℕ) : extreme a v=spikes a v := by
  induction a with
  | zero =>
    ext xs
    have ne : v≠1 := by omega
    simp [extreme,tuples,ne,spikes]
  | succ a ih =>
    ext xs
    rw [mem_extreme,spikes,Finset.mem_insert,Finset.mem_image]
    cases xs with
    | nil => simp
    | cons x xs =>
      constructor
      · rintro ⟨len,pos,pr,ex⟩
        have l : xs.length=a := by simpa using len
        have xp := pos x List.mem_cons_self
        have ps (y : ℕ) (mem : y∈xs) := pos y (List.mem_cons_of_mem x mem)
        change x*xs.prod=v at pr
        change (x-1+excess xs)+1=v at ex
        by_cases one : x=1
        · subst x
          right
          refine ⟨xs,ih ▸ (mem_extreme ..).mpr ⟨l,ps,by simpa using pr,by simpa using ex⟩,rfl⟩
        · left
          have bound := excess_bound ps
          have mx := Nat.mul_le_mul_right (xs.prod-1) (by omega : 2≤x)
          rw [Nat.mul_sub_left_distrib x,Nat.mul_one] at mx
          have p : xs.prod=1 := by omega
          have val : x=v := by simpa only [p,mul_one] using pr
          exact List.cons.injEq .. |>.mpr ⟨val,l ▸ ones_of_prod_one xs p⟩
      · rintro (eq|⟨zs,h,e⟩)
        · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          refine ⟨by simp,?_,by simp,?_⟩
          · intro i hi; rcases List.mem_cons.mp hi with rfl|hr
            · omega
            · have := List.eq_of_mem_replicate hr; omega
          · simp [excess]; omega
        · obtain ⟨rfl,rfl⟩ := List.cons.inj e
          obtain ⟨l,pos,p,ex⟩ := (mem_extreme ..).mp (ih ▸ h)
          exact ⟨by simp [l],by simpa using pos,by simpa using p,by simpa [excess] using ex⟩

theorem defect {v : ℕ} (hv : 2≤v) (a f : ℕ) :
    (fixedPoly a f v).eval ((v-2:ℕ):ℚ) - (count a f (v-2) v:ℚ) =
      if f=0 then (a:ℚ) else 0 := by
  have h := first_omission a f (v-2)
  rw [show v-2+2=v by omega,classify hv,spike_count hv] at h
  exact h

end KaprekarBoundaryExtremes
