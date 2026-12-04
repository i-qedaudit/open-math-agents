import SixFoldPictures

/-! Counts in the transfer recurrence are cardinalities of sets of optimal bounded pictures. -/
namespace SixFoldBuckets
open SixFoldWords SixFoldRealization SixFoldPictures SixFoldCensus SixFoldPaths SixFoldStats SixFoldTable
open SixFoldSymmetry CrosswordRigidity FerlandBounds RectGrid Finset

def bucket (o : Bool) (t j : ℕ) := {b : Picture 6 (width o t) // b ∈ winners 6 (width o t) ∧ blackSquares b=2*j}

theorem select_count {o : Bool} {t a : ℕ} (best : IsGreatest (scores 6 (width o t)) a)
    (P : Picture 6 (width o t) → Prop) (test : Trace → Bool)
    (agrees : ∀ p ∈ draws o t 0,test p=true ↔ p.clues=a ∧ P (display o t p)) :
    Nat.card {b : Picture 6 (width o t) // b ∈ winners 6 (width o t) ∧ P b}=((draws o t 0).filter test).length := by
  let ix := ((draws o t 0).filter test).toFinset
  let f (p : ix) := display o t p.val
  have member {p : Trace} : p ∈ ix ↔ p ∈ draws o t 0 ∧ test p=true := by simp [ix]
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (SixFoldPictures.injective (member.mp x.2).1 (member.mp y.2).1 eq)
  let subset : Set (Picture 6 (width o t)) := {b | b ∈ winners 6 (width o t) ∧ P b}
  have rangeEq : subset=Set.range f := by
    ext b
    constructor
    · rintro ⟨⟨g,ok,rfl⟩,holds⟩
      obtain ⟨p,hp,img,score⟩ := complete ok.1
      have val := ok.2.unique best
      exact ⟨⟨p,member.mpr ⟨hp,(agrees p hp).mpr ⟨score.trans val,img.symm ▸ holds⟩⟩⟩,img⟩
    · rintro ⟨p,rfl⟩
      obtain ⟨hp,selected⟩ := member.mp p.2
      obtain ⟨eq,holds⟩ := (agrees _ hp).mp selected
      obtain ⟨rules,score,_⟩ := sound hp
      exact ⟨⟨_,⟨rules,(score.trans eq).symm ▸ best⟩,rfl⟩,holds⟩
  change Nat.card subset=_
  rw [rangeEq,←Nat.card_congr (Equiv.ofInjective f inj),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_of_nodup ((distinct_paths o t (by decide : 0<234)).filter test)

theorem black_count {o : Bool} {t a : ℕ} (best : IsGreatest (scores 6 (width o t)) a)
    (score : height (start o t)=a+1) (j : ℕ) : Nat.card (bucket o t j)=weight (start o t) j := by
  change Nat.card {b : Picture 6 (width o t) // _ ∧ blackSquares b=2*j}=_
  rw [select_count best _ (inBucket (a+1) j),←List.countP_eq_length_filter]
  · change count (draws o t 0) (a+1) j=_
    have h := (statistics o t 0).2 (a+1) (by change height (start o t) ≤ _; omega) j
    change count (draws o t 0) (a+1) j=contribution (start o t) (a+1) j at h
    rw [h]
    cases e : start o t with
    | none => simp [e,height] at score
    | some v => obtain ⟨b,p⟩ := v; simpa [e,height,contribution,weight] using (show (if b+1=a+1 then coefficient p j else 0)=coefficient p j by
          have eq : b+1=a+1 := by simpa [e,height] using score
          simp [eq])
  · intro p hp
    simp only [inBucket,decide_eq_true_eq,Nat.add_right_cancel_iff,(sound hp).2.2]
    omega

theorem all_even {o : Bool} {t : ℕ} {b : Picture 6 (width o t)} (win : b ∈ winners 6 (width o t)) :
    ∃ j,blackSquares b=2*j := by
  obtain ⟨g,ok,rfl⟩ := win
  obtain ⟨p,hp,img,_⟩ := complete ok.1
  exact ⟨p.pairs,img ▸ (sound hp).2.2⟩

theorem partition (ps : List Trace) (a N : ℕ) (bound : ∀ p ∈ ps,p.pairs<N) :
    ps.countP (fun p => p.clues==a)=∑ j ∈ range N,count ps (a+1) j := by
  induction ps with
  | nil => simp [count]
  | cons p ps ih =>
    have smaller := ih (fun q h => bound q (by simp [h]))
    have inside : p.pairs ∈ range N := mem_range.mpr (bound p (by simp))
    simp only [List.countP_cons,count,List.countP_cons] at smaller ⊢
    rw [sum_add_distrib,←smaller]
    congr 1
    by_cases yes : p.clues=a
    · simp [inBucket,yes,inside]
    · simp [inBucket,yes]

theorem total_as_sum {o : Bool} {t a : ℕ} (best : IsGreatest (scores 6 (width o t)) a)
    (score : height (start o t)=a+1) (extra : ℕ) : ∃ N≥extra,
    Nat.card (winners 6 (width o t))=∑ j ∈ range N,weight (start o t) j := by
  let ps := draws o t 0
  let N := (ps.map Trace.pairs).sum+1+extra
  have bound (p : Trace) (h : p ∈ ps) : p.pairs<N := by
    have leSum (v : ℕ) (xs : List ℕ) (hv : v ∈ xs) : v ≤ xs.sum := by
      induction xs with
      | nil => simp at hv
      | cons x xs ih =>
        rcases List.mem_cons.1 hv with rfl|hv
        · simp
        · exact (ih hv).trans (Nat.le_add_left xs.sum x)
    have le := leSum p.pairs _ (List.mem_map.2 ⟨p,h,rfl⟩ : p.pairs ∈ ps.map Trace.pairs)
    dsimp [N]
    omega
  refine ⟨N,by dsimp [N]; omega,?_⟩
  have tot : Nat.card (winners 6 (width o t))=ps.countP (fun p => p.clues==a) := by
    simpa [ps,List.countP_eq_length_filter] using select_count best (fun _ => True) (fun p => p.clues==a) (by simp)
  rw [tot,partition ps a N bound]
  apply sum_congr rfl
  intro j _
  have h := (statistics o t 0).2 (a+1) (by change height (start o t) ≤ _; omega) j
  change count ps (a+1) j=contribution (start o t) (a+1) j at h
  rw [h]
  cases e : start o t with
  | none => simp [e,height] at score
  | some v =>
    obtain ⟨b,p⟩ := v
    have eq : b+1=a+1 := by simpa [e,height] using score
    simp [contribution,weight,eq]

end SixFoldBuckets
