import ShuffleEnumeration

namespace TreeWronskian

open Equiv Finset SignedReturns
open scoped BigOperators Classical

/-- The ranks within each consecutive block preserve their natural order. -/
def orderedBlocks {A : Type*} [Preorder A] : (ds : List ℕ) → (Fin ds.sum → A) → Prop
  | [], _ => True
  | d::ds, f => StrictMono (fun i : Fin d => f (i.castAdd ds.sum)) ∧
      orderedBlocks ds (fun j : Fin ds.sum => f (j.natAdd d))

theorem ordered_comp {A B : Type*} [Preorder A] [Preorder B] (g : A ↪o B) (ds : List ℕ) (f : Fin ds.sum → A) :
    orderedBlocks ds (g ∘ f) ↔ orderedBlocks ds f := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    unfold orderedBlocks
    have hh : StrictMono (fun i : Fin d => (g ∘ f) (i.castAdd ds.sum)) ↔
        StrictMono (fun i : Fin d => f (i.castAdd ds.sum)) :=
      ⟨fun h _ _ hij => g.lt_iff_lt.mp (h hij),fun h _ _ hij => g.strictMono (h hij)⟩
    rw [hh]
    exact and_congr_right' (ih _)

private theorem perm_strict {n : ℕ} (π : Perm (Fin n)) : StrictMono π ↔ π=1 := by
  constructor
  · intro h
    have he := Subsingleton.elim (h.orderIsoOfSurjective _ π.surjective) (OrderIso.refl _)
    exact Equiv.ext fun i => congrArg (fun e : Fin n ≃o Fin n => e i) he
  · rintro rfl; exact strictMono_id

theorem ordered_blockPerm (d : ℕ) (ds : List ℕ) (S : Selection d ds.sum)
    (π : Perm (Fin d)) (τ : Perm (Fin ds.sum)) :
    orderedBlocks (d::ds) (blockPerm S π τ) ↔ π=1 ∧ orderedBlocks ds τ := by
  change (StrictMono (fun i : Fin d => (blockPerm S π τ) (i.castAdd ds.sum)) ∧
      orderedBlocks ds (fun j : Fin ds.sum => (blockPerm S π τ) (j.natAdd d))) ↔ _
  simp only [block_left,block_right]
  have h : StrictMono (fun i => leftOrder S (π i)) ↔ StrictMono π :=
    ⟨fun h _ _ hij => (leftOrder S).lt_iff_lt.mp (h hij),fun h => (leftOrder S).strictMono.comp h⟩
  rw [h,perm_strict]
  exact and_congr_right' (ordered_comp (rightOrder S) ds τ)

noncomputable def blockSum (ds : List ℕ) : ℤ :=
  ∑ π : Perm (Fin ds.sum), if orderedBlocks ds π then (Perm.sign π : ℤ) else 0

theorem blockSum_nil : blockSum []=1 := by
  let _ : Subsingleton (Perm (Fin ([] : List ℕ).sum)) := ⟨fun _ _ => Equiv.ext fun i => Fin.elim0 i⟩
  unfold blockSum
  rw [Fintype.sum_subsingleton _ (1 : Perm (Fin ([] : List ℕ).sum)),if_pos (by trivial),map_one]
  rfl

theorem blockSum_cons (d : ℕ) (ds : List ℕ) :
    blockSum (d::ds)=(∑ S : Selection d ds.sum, (Perm.sign (shuffle S) : ℤ))*blockSum ds := by
  let F (π : Perm (Fin (d+ds.sum))) := if orderedBlocks (d::ds) π then (Perm.sign π : ℤ) else 0
  change (∑ π, F π)=_
  rw [sum_by_block F,sum_mul]
  refine sum_congr rfl fun S _ => ?_
  unfold F blockSum
  rw [sum_eq_single (1 : Perm (Fin d))]
  · rw [mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [ordered_blockPerm,block_sign]
    by_cases h : orderedBlocks ds τ <;> simp [h]
  · intro π _ h
    exact sum_eq_zero fun τ _ => by rw [ordered_blockPerm,if_neg (fun he => h he.1)]
  · simp

def oddParts (ds : List ℕ) := (ds.map (·%2)).sum
def halves (ds : List ℕ) := ds.map (·/2)

theorem parts_sum (ds : List ℕ) : ds.sum=2*(halves ds).sum+oddParts ds := by
  induction ds with
  | nil => simp [oddParts,halves]
  | cons d ds ih =>
    simp only [List.sum_cons,halves,List.map_cons,oddParts] at ih ⊢
    omega

theorem blockSum_formula (ds : List ℕ) :
    blockSum ds = if oddParts ds≤1 then ((halves ds).multinomial : ℤ) else 0 := by
  induction ds with
  | nil => simp [blockSum_nil,oddParts,halves,List.multinomial,Finsupp.multinomial]
  | cons d ds ih =>
    rw [blockSum_cons,shuffle_sum_formula,ih]
    have htotal := parts_sum ds
    have ho : oddParts (d::ds)=d%2+oddParts ds := rfl
    have hh : halves (d::ds)=d/2::halves ds := rfl
    rw [ho,hh,List.multinomial_cons,Nat.cast_mul]
    by_cases h : oddParts ds≤1
    · have hhalf : ds.sum/2=(halves ds).sum := by omega
      rw [if_pos h,hhalf]
      by_cases hbad : d%2=1 ∧ ds.sum%2=1
      · rw [if_pos hbad,zero_mul,if_neg (by omega)]
      · rw [if_neg hbad,if_pos (by omega)]
    · rw [if_neg h,mul_zero,if_neg (by omega)]

end TreeWronskian
