import OrderedWeightSums
import SemilinearReturnWidths
import KaprekarIntervalWeights

/-! The full ordinary Kaprekar histogram transition has a semilinear graph. -/
namespace KaprekarSemilinearGraph
open KaprekarHistograms KaprekarIntervalWords KaprekarIntervalWeights KaprekarWidth KaprekarDigits
open Set Pointwise

private def ray {M : Type*} [AddCommMonoid M] (v : M) := Set.range (fun n : ℕ => n • v)

private theorem ray_semilinear {M : Type*} [AddCommMonoid M] (v : M) : IsSemilinearSet (ray v) := by
  have eq : ray v = (AddSubmonoid.closure {v} : Set M) := by
    ext x
    exact AddSubmonoid.mem_closure_singleton.symm
  exact eq ▸ IsSemilinearSet.closure_of_finite (Set.finite_singleton _)

private def ends {b : ℕ} (m : Fin b) (o i : Edge b) := around m o ∧ around m i ∧ encloses o i
private def allowed {b : ℕ} (m : Fin b) (o i e : Edge b) :=
  around m e ∧ encloses o e ∧ encloses e i

private theorem good_many {b : ℕ} (m : Fin b) (o i : Edge b) (es : List (Edge b)) :
    good m (o::(es++[i])) ↔ ends m o i ∧ es.Pairwise encloses ∧ ∀ e∈es, allowed m o i e := by
  simp [good,ends,allowed,List.pairwise_append,List.pairwise_cons]
  grind

private def middle {b : ℕ} (m : Fin b) (o i : Edge b) : Set (Both b) :=
  {q | ∃ es : List (Edge b), es.Pairwise encloses ∧ (∀ e∈es, allowed m o i e) ∧ (es.map inner).sum=q}

private def picture {b : ℕ} (f : Hist b → Hist b) (w : List ℤ) : Both b := (hist b w,f (hist b w))

private structure Rule (b : ℕ) where
  next : Hist b → Hist b
  constant : Fin b → Both b
  onePair : Edge b → Both b
  noPairs (m : Fin b) (z : ℕ) : picture next (word m z [])=z • constant m
  onePair_eq (m : Fin b) (z : ℕ) (e : Edge b) (ok : good m [e]) :
    picture next (word m z [e])=onePair e + z • center m
  manyPairs (m : Fin b) (z : ℕ) (o i : Edge b) (es : List (Edge b)) (ok : good m (o::(es++[i]))) :
    picture next (word m z (o::(es++[i])))=marked o i+(es.map inner).sum+z • center m

private def forms {b : ℕ} (rule : Rule b) : Set (Both b) :=
  (⋃ m : Fin b, ray (rule.constant m)) ∪
  (⋃ (m : Fin b) (e : {e : Edge b // around m e}), {rule.onePair e.1} + ray (center m)) ∪
  (⋃ (m : Fin b) (p : {p : Edge b × Edge b // ends m p.1 p.2}),
    {marked p.1.1 p.1.2} + middle m p.1.1 p.1.2 + ray (center m))

private theorem forms_semilinear {b : ℕ} (rule : Rule b) : IsSemilinearSet (forms rule) := by
  have mid (m : Fin b) (o i : Edge b) : IsSemilinearSet (middle m o i) :=
    OrderedWeightSums.semilinear inner (allowed m o i) encloses (fun _ => ⟨le_rfl,le_rfl⟩)
  refine IsSemilinearSet.union (.union (.iUnion fun _ => ray_semilinear _)
    (.iUnion fun _ => .iUnion fun _ => (IsSemilinearSet.singleton _).add (ray_semilinear _))) ?_
  exact .iUnion fun _ => .iUnion fun _ => (((IsSemilinearSet.singleton _).add (mid _ _ _)).add (ray_semilinear _))

private theorem represented {b : ℕ} (rule : Rule b) (q : Both b) :
    q∈forms rule ↔ ∃ (m : Fin b) (es : List (Edge b)) (z : ℕ),
      good m es ∧ picture rule.next (word m z es)=q := by
  simp only [forms,mem_union,mem_iUnion]
  constructor
  · rintro ((⟨m,z,eq⟩ | ⟨m,e,v,hv,t,ht,eq⟩) | ⟨m,p,u,hu,t,ht,eq⟩)
    · exact ⟨m,[],z,⟨by simp,by simp⟩,(rule.noPairs m z).trans eq⟩
    · obtain ⟨z,rfl⟩ := ht
      obtain rfl := Set.mem_singleton_iff.mp hv
      have ok : good m [e.1] := ⟨by simp,by simpa using e.2⟩
      exact ⟨m,[e.1],z,ok,(rule.onePair_eq m z e.1 ok).trans eq⟩
    · obtain ⟨z,rfl⟩ := ht
      obtain ⟨a,ha,v,hv,rfl⟩ := hu
      obtain rfl := Set.mem_singleton_iff.mp ha
      obtain ⟨es,ord,adm,rfl⟩ := hv
      have ok := (good_many m p.1.1 p.1.2 es).mpr ⟨p.2,ord,adm⟩
      exact ⟨m,_,z,ok,(rule.manyPairs m z _ _ _ ok).trans eq⟩
  · rintro ⟨m,es,z,ok,rfl⟩
    cases es with
    | nil => exact Or.inl (.inl ⟨m,z,(rule.noPairs m z).symm⟩)
    | cons o tail =>
      rcases List.eq_nil_or_concat' tail with rfl|⟨es,i,rfl⟩
      · exact Or.inl (.inr ⟨m,⟨o,ok.2 o (by simp)⟩,rule.onePair o,rfl,z • center m,⟨z,rfl⟩,
          (rule.onePair_eq m z o ok).symm⟩)
      · obtain ⟨endpoints,order,adm⟩ := (good_many m o i es).mp ok
        refine Or.inr ⟨m,⟨(o,i),endpoints⟩,marked o i+(es.map inner).sum,?_,z • center m,⟨z,rfl⟩,
          (rule.manyPairs m z o i es ok).symm⟩
        exact ⟨marked o i,rfl,_,⟨es,order,adm,rfl⟩,rfl⟩

private theorem sorted_representation {b : ℕ} (hb : 2≤b) (rule : Rule b) (h : Hist b) :
    (h,rule.next h)∈forms rule := by
  let s := sorted (spell h)
  have perm : s.Perm (spell h) := List.perm_insertionSort _ _
  have ord : s.Pairwise (·≤·) := List.pairwise_insertionSort _ _
  have validS : valid b s := fun d hd => valid_spell h d (perm.mem_iff.mp hd)
  obtain ⟨p,z,peel⟩ := peel_sorted s ord
  obtain ⟨m,es,ok,eq,_⟩ := extract hb peel ord validS
  have same : hist b s=h := ((perm_iff validS (valid_spell h)).mp perm).trans (hist_spell h)
  refine (represented rule _).mpr ⟨m,es,z,ok,?_⟩
  rw [← eq]
  exact Prod.ext same (congrArg rule.next same)

private theorem graph_of_rule {b : ℕ} (hb : 2≤b) (rule : Rule b) :
    IsSemilinearSet (SemilinearReturnWidths.graph rule.next) := by
  have eq : SemilinearReturnWidths.graph rule.next=forms rule := by
    ext ⟨h,t⟩
    change rule.next h=t ↔ _
    constructor
    · rintro rfl; exact sorted_representation hb rule h
    · intro hq
      obtain ⟨m,es,z,_,e⟩ := (represented rule _).mp hq
      have first : hist b (word m z es)=h := congrArg Prod.fst e
      have second : rule.next (hist b (word m z es))=t := congrArg Prod.snd e
      exact (congrArg rule.next first).symm.trans second
  exact eq ▸ forms_semilinear rule

theorem graph_semilinear {b : ℕ} (hb : 2≤b) :
    IsSemilinearSet (SemilinearReturnWidths.graph (advance b)) := by
  let rule : Rule b := {
    next := advance b, constant := fun m => (unit b (digit m),0), onePair := single
    noPairs := fun m z => by
      simpa only [picture,step_word _ (valid_word m z []),observation] using flat hb m z
    onePair_eq := fun m z e ok => by
      simpa only [picture,step_word _ (valid_word m z [e]),observation] using one hb m z e ok
    manyPairs := fun m z o i es ok => by
      simpa only [picture,step_word _ (valid_word m z (o::(es++[i]))),observation] using many hb m z o i es ok }
  exact graph_of_rule hb rule

theorem padded_graph_semilinear {b : ℕ} (hb : 2≤b) :
    IsSemilinearSet (SemilinearReturnWidths.graph (paddedAdvance b)) := by
  let rule : Rule b := {
    next := paddedAdvance b, constant := fun m => (unit b (digit m),unit b 0), onePair := paddedSingle
    noPairs := fun m z => by
      simpa only [picture,padded_step_word _ (valid_word m z []),paddedObservation] using padded_flat hb m z
    onePair_eq := fun m z e ok => by
      simpa only [picture,padded_step_word _ (valid_word m z [e]),paddedObservation] using padded_one hb m z e ok
    manyPairs := fun m z o i es ok => by
      simpa only [picture,padded_step_word _ (valid_word m z (o::(es++[i]))),paddedObservation] using padded_many hb m z o i es ok }
  exact graph_of_rule hb rule

end KaprekarSemilinearGraph
