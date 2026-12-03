import Mathlib

/-! Width descent from a finite family of integer regions for octal Kaprekar cycles. -/
namespace OctalDescent

def stageNext (k : ℕ) : ℕ := if k < 18 then k + 1 else 15
def stage : ℕ → ℕ
  | 0 => 0
  | j+1 => stageNext (stage j)

theorem stage_bound (j : ℕ) : stage j ≤ 18 := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [stage, stageNext]
    split <;> omega

theorem stage_stable (j : ℕ) (h : 15 ≤ j) : 15 ≤ stage j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => decide
  | succ k ih =>
    change 15 ≤ stageNext (stage (15+k))
    unfold stageNext
    split <;> omega

theorem periodic_zero_bound (f : ℕ → ℤ) (n : ℕ) (hn : 0<n)
    (per : Function.Periodic f n) (step : ∀ i, f (i+1) ≤ max 1 (f i)) (i : ℕ) :
    max 1 (f i) = max 1 (f 0) := by
  let g (j : ℕ) := max 1 (f j)
  have anti : Antitone g := antitone_nat_of_succ_le (fun j => max_le (le_max_left 1 _) (step j))
  have hp : Function.Periodic g n := fun j => by simp [g,per j]
  change g i = g 0
  apply le_antisymm (anti (Nat.zero_le i))
  rw [← hp.nat_mul i 0,zero_add]
  exact anti (Nat.le_mul_of_pos_right i hn)

structure Certificate (S : Type*) where
  valid : S → Prop
  listed : S → Prop
  next : S → S → Prop
  zeroCount : S → ℤ
  sevenCount : S → ℤ
  down : S → S
  region : ℕ → ℤ → S → Prop
  closed : ∀ s t, valid s → listed s → next s t → listed t
  zero_bound : ∀ s t, valid s → next s t → zeroCount t ≤ max 1 (zeroCount s)
  entry : ∀ s, valid s → ¬ listed s → region 0 (sevenCount s) s
  transfer : ∀ k w s t, k ≤ 18 → region k w s → next s t → w ≤ sevenCount t →
    (2 ≤ zeroCount s → zeroCount t = zeroCount s) → ¬ listed t → region (stageNext k) w t
  peel : ∀ k w s, 15 ≤ k → k ≤ 18 → region k w s →
    valid (down s) ∧ ¬ listed (down s) ∧
    (sevenCount (down s)).toNat < (sevenCount s).toNat ∧
    ∀ t, next s t → (2 ≤ zeroCount s → zeroCount t = zeroCount s) → next (down s) (down t)

variable {S : Type*}

private theorem later (o : ℕ → S) (n : ℕ) (hn : 0<n) (per : Function.Periodic o n)
    (m i : ℕ) : ∃ j, 15 ≤ j ∧ o (m+j) = o i := by
  let b := m+15
  have h : b ≤ b*n := Nat.le_mul_of_pos_right b hn
  refine ⟨i+b*n-m,by dsimp [b] at *; omega,?_⟩
  have heq : m + (i+b*n-m) = i+b*n := by dsimp [b] at *; omega
  rw [heq]
  exact per.nat_mul b i

private theorem entirely_listed (C : Certificate S) (o : ℕ → S) (n : ℕ) (hn : 0<n)
    (per : Function.Periodic o n) (val : ∀ i, C.valid (o i))
    (nx : ∀ i, C.next (o i) (o (i+1))) {m : ℕ} (hm : C.listed (o m)) :
    ∀ i, C.listed (o i) := by
  have f (j : ℕ) : C.listed (o (m+j)) := by
    induction j with
    | zero => simpa using hm
    | succ j ih => exact C.closed _ _ (val _) ih (nx _)
  intro i
  obtain ⟨j,_,h⟩ := later o n hn per m i
  exact h ▸ f j

/-- An unlisted periodic orbit would descend to an unlisted periodic orbit with fewer sevens. -/
theorem complete (C : Certificate S) (o : ℕ → S) (n : ℕ) (hn : 0<n)
    (per : Function.Periodic o n) (val : ∀ i, C.valid (o i))
    (nx : ∀ i, C.next (o i) (o (i+1))) : ∀ i, C.listed (o i) := by
  by_contra! miss
  let Bad (k : ℕ) : Prop := ∃ a : ℕ → S, Function.Periodic a n ∧
    (∀ i, C.valid (a i)) ∧ (∀ i, C.next (a i) (a (i+1))) ∧
    (∀ i, ¬ C.listed (a i)) ∧ (C.sevenCount (a 0)).toNat = k
  have allmiss (i : ℕ) : ¬C.listed (o i) := by
    intro hi
    obtain ⟨j,hj⟩ := miss
    exact hj (entirely_listed C o n hn per val nx hi j)
  have ex : ∃ k, Bad k := ⟨_,o,per,val,nx,allmiss,rfl⟩
  classical
  obtain ⟨a,ap,av,an,am,ak⟩ := Nat.find_spec ex
  obtain ⟨m,_,hmin⟩ := (Finset.range n).exists_min_image (fun i => C.sevenCount (a i))
    ⟨0,Finset.mem_range.mpr hn⟩
  let w := C.sevenCount (a m)
  have floorZ (i : ℕ) : w ≤ C.sevenCount (a i) := by
    rw [← ap.map_mod_nat i]
    exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hn))
  have stableZeros (i : ℕ) (hq : 2 ≤ C.zeroCount (a i)) :
      C.zeroCount (a (i+1)) = C.zeroCount (a i) := by
    have qp : Function.Periodic (fun j => C.zeroCount (a j)) n := fun j => congrArg C.zeroCount (ap j)
    have flat := periodic_zero_bound _ n hn qp (fun j => C.zero_bound _ _ (av j) (an j))
    have h0 := flat i
    have h1 := flat (i+1)
    change max 1 (C.zeroCount (a i)) = _ at h0
    change max 1 (C.zeroCount (a (i+1))) = _ at h1
    omega
  have reach (j : ℕ) : C.region (stage j) w (a (m+j)) := by
    induction j with
    | zero => simpa [stage,w] using C.entry _ (av m) (am m)
    | succ j ih =>
      exact C.transfer _ _ _ _ (stage_bound _) ih (an _) (floorZ _) (stableZeros _) (am _)
  have inStable (i : ℕ) : ∃ k, 15 ≤ k ∧ k ≤ 18 ∧ C.region k w (a i) := by
    obtain ⟨j,hj,he⟩ := later a n hn ap m i
    exact ⟨_,stage_stable j hj,stage_bound j,he ▸ reach j⟩
  have lowered (i : ℕ) : C.valid (C.down (a i)) ∧ ¬C.listed (C.down (a i)) ∧
      (C.sevenCount (C.down (a i))).toNat < (C.sevenCount (a i)).toNat ∧
      ∀ t, C.next (a i) t → (2 ≤ C.zeroCount (a i) → C.zeroCount t = C.zeroCount (a i)) →
      C.next (C.down (a i)) (C.down t) := by
    obtain ⟨k,lk,uk,mem⟩ := inStable i
    exact C.peel k w _ lk uk mem
  have adp : Function.Periodic (fun i => C.down (a i)) n := fun i => congrArg C.down (ap i)
  have smaller : Bad (C.sevenCount (C.down (a 0))).toNat :=
    ⟨fun i => C.down (a i),adp,fun i => (lowered i).1,
      fun i => (lowered i).2.2.2 _ (an i) (stableZeros i),fun i => (lowered i).2.1,rfl⟩
  have strict := (lowered 0).2.2.1
  rw [ak] at strict
  exact Nat.find_min ex strict smaller

end OctalDescent
