import RankRuns

/-! Certification of a transition by ranked input, signed-gap, and output runs. -/
namespace RankRunStep
open RankRuns LiftCore LiftBags

private theorem interior_preimage {B d j : ℤ} (hb : 0<B) (lim : -B<d ∧ d<B) (x : 1≤j ∧ j<B) :
    rep B (-d)=j ↔ d= -j ∨ d=B-j := by
  obtain neg|zero|pos := lt_trichotomy d 0
  · rw [rep_same (by omega : 1 ≤ -d ∧ -d ≤ B)]
    omega
  · subst d
    rw [neg_zero,rep_zero hb]
    omega
  · rw [rep_neg (by omega : 1≤d ∧ d<B)]
    omega

private theorem top_preimage {B d : ℤ} (hb : 0<B) (lim : -B<d ∧ d<B) : rep B (-d)=B ↔ d=0 := by
  obtain neg|zero|pos := lt_trichotomy d 0
  · rw [rep_same (by omega : 1 ≤ -d ∧ -d ≤ B)]
    omega
  · subst d
    simp [rep_zero hb]
  · rw [rep_neg (by omega : 1≤d ∧ d<B)]
    omega

theorem projected {B j : ℤ} (hb : 0<B) (lo : 1≤j) (hi : j≤B) (g : Bag)
    (bd : ∀ d∈g, -B<d ∧ d<B) :
    (g.map (fun d => rep B (-d))).count j=(if j=B then g.count 0 else g.count (-j)+g.count (B-j)) := by
  by_cases top : j=B
  · subst j
    rw [if_pos rfl]
    induction g using Multiset.induction_on with
    | empty => simp
    | cons d g ih =>
      have lim := bd d (Multiset.mem_cons_self _ _)
      have tail := ih (fun z hz => bd z (Multiset.mem_cons_of_mem hz))
      simp only [Multiset.map_cons,Multiset.count_cons,tail]
      have h := top_preimage hb lim
      split_ifs <;> omega
  · rw [if_neg top]
    induction g using Multiset.induction_on with
    | empty => simp
    | cons d g ih =>
      have lim := bd d (Multiset.mem_cons_self _ _)
      have tail := ih (fun z hz => bd z (Multiset.mem_cons_of_mem hz))
      simp only [Multiset.map_cons,Multiset.count_cons,tail]
      have h := interior_preimage hb lim (show 1≤j ∧ j<B by omega)
      split_ifs <;> omega

theorem transition {B : ℕ} (hb : 0<B) (s g y : List Run) (src : fit 1 B s)
    (gap : fit (1-(B:ℤ)) ((B:ℤ)-1) g) (dst : fit 1 B y) (size : total s=total g)
    (ranks : ∀ i : ℕ, i<total s → value s (total s-1-i)-value s i = -value g i)
    (unit : 0 < multiplicity (-1) g) (counts : ∀ j : ℤ, 1≤j → j≤(B:ℤ) →
      multiplicity j y=if j=B then multiplicity 0 g else multiplicity (-j) g+multiplicity (B-j) g) :
    ready B (bag (word s)) ∧ advance B (bag (word s))=bag (word y) := by
  obtain ⟨so,bd⟩ := ordered src
  have form := signed_word size ranks
  have present : (-1:ℤ)∈word g := Multiset.count_pos.mp
    (show 0 < (bag (word g)).count (-1:ℤ) by rwa [count_word])
  have bound : ∀ d∈bag (word g), -(B:ℤ)<d ∧ d<(B:ℤ) := by
    intro d mem
    have h := (ordered gap).2 d mem
    omega
  rw [ready,advance,asc_from so,form]
  refine ⟨⟨bd,List.mem_map.mpr ⟨-1,present,by decide⟩⟩,?_⟩
  rw [reduced,form,List.map_map,bag_map]
  ext j
  by_cases ok : 1≤j ∧ j≤(B:ℤ)
  · change ((bag (word g)).map (fun d => rep B (-d))).count j=_
    rw [projected (by exact_mod_cast hb) ok.1 ok.2 _ bound]
    simpa only [count_word] using (counts j ok.1 ok.2).symm
  · have noOut : j∉(bag (word g)).map (fun d => rep B (-d)) := by
      rintro h
      obtain ⟨d,_,rfl⟩ := Multiset.mem_map.mp h
      exact ok (rep_bound (by exact_mod_cast hb) _)
    have noDst : j∉bag (word y) := fun h => ok ((ordered dst).2 _ h)
    exact (Multiset.count_eq_zero_of_notMem noOut).trans (Multiset.count_eq_zero_of_notMem noDst).symm

end RankRunStep
