import LiftFamily

/-! Run-length encodings of affine rank intervals in a sorted digit word. -/
namespace RankRuns
open LiftCore LiftBags LiftRuns LiftFamily

structure Run where
  first : ℤ
  levels : ℕ
  copies : ℕ

def ramp (r : Run) : Word := fill (fun _ => r.copies) (labels r.first r.levels)

def span (r : Run) := r.levels*r.copies

theorem mass (r : Run) : bag (ramp r)=r.copies • bag (labels r.first r.levels) := fill_const ..

theorem length_ramp (r : Run) : (ramp r).length=span r := by
  have eq := congrArg Multiset.card (mass r)
  simpa [span,Nat.mul_comm] using eq

theorem rank_ramp (r : Run) (i : ℕ) (hi : i<(ramp r).length) :
    (ramp r)[i]=r.first+((i/r.copies:ℕ):ℤ) := by
  rcases r with ⟨a,n,c⟩
  induction n generalizing a i with
  | zero => simp [ramp,fill,labels] at hi
  | succ n ih =>
    change i < (List.replicate c a ++ ramp ⟨a+1,n,c⟩).length at hi
    change (List.replicate c a ++ ramp ⟨a+1,n,c⟩)[i]=a+((i/c:ℕ):ℤ)
    by_cases low : i<c
    · rw [List.getElem_append_left (by simpa using low),List.getElem_replicate,Nat.div_eq_of_lt low]
      simp
    · have pos : 0<c := by
        rw [List.length_append,List.length_replicate,length_ramp] at hi
        change i<c+n*c at hi
        by_contra! h
        simp [show c=0 by omega] at hi
      rw [List.getElem_append_right (by simpa using (le_of_not_gt low)),ih]
      simp only [List.length_replicate]
      have eq := Nat.add_div_right (i-c) pos
      rw [Nat.sub_add_cancel (by omega : c ≤ i)] at eq
      omega

def word : List Run → Word
  | [] => []
  | r::rs => ramp r ++ word rs

def total : List Run → ℕ
  | [] => 0
  | r::rs => span r+total rs

theorem length_word (rs : List Run) : (word rs).length=total rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [word,total,List.length_append,length_ramp,ih]

def value : List Run → ℕ → ℤ
  | [], _ => 0
  | r::rs, i => if i<span r then r.first+((i/r.copies:ℕ):ℤ) else value rs (i-span r)

theorem rank_word (rs : List Run) (i : ℕ) (hi : i<(word rs).length) :
    (word rs)[i]=value rs i := by
  induction rs generalizing i with
  | nil => simp [word] at hi
  | cons r rs ih =>
    change i < (ramp r ++ word rs).length at hi
    change (ramp r ++ word rs)[i]=_
    by_cases low : i<span r
    · have hl : i < (ramp r).length := (length_ramp r).symm ▸ low
      rw [List.getElem_append_left hl,rank_ramp,value,if_pos low]
    · have hl : (ramp r).length ≤ i := by rw [length_ramp]; omega
      rw [List.getElem_append_right hl,ih,length_ramp,value,if_neg low]

def fit (lo hi : ℤ) : List Run → Prop
  | [] => True
  | r::rs => lo≤r.first ∧ r.first+r.levels-1≤hi ∧ fit (r.first+r.levels) hi rs

theorem ordered {lo hi : ℤ} {rs : List Run} (h : fit lo hi rs) :
    (word rs).Pairwise (· ≤ ·) ∧ ∀ d∈word rs, lo≤d ∧ d≤hi := by
  induction rs generalizing lo with
  | nil => simp [word]
  | cons r rs ih =>
    obtain ⟨lb,ub,tail⟩ := h
    obtain ⟨ord,bd⟩ := ih tail
    have inside {d : ℤ} (mem : d∈ramp r) : r.first≤d ∧ d<r.first+r.levels :=
      labels_mem.mp (fill_mem.mp mem).1
    have row : (ramp r).Pairwise (· ≤ ·) := fill_order _ ((labels_order ..).imp le_of_lt)
    refine ⟨List.pairwise_append.mpr ⟨row,ord,fun a ha d hd => (inside ha).2.le.trans (bd _ hd).1⟩,?_⟩
    intro d mem
    obtain first|rest := List.mem_append.mp mem
    · have := inside first
      omega
    · have := bd _ rest
      omega

def multiplicity (d : ℤ) : List Run → ℕ
  | [] => 0
  | r::rs => (if r.first≤d ∧ d<r.first+r.levels then r.copies else 0)+multiplicity d rs

theorem count_word (rs : List Run) (d : ℤ) : (bag (word rs)).count d=multiplicity d rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [word,bag_append,Multiset.count_add,ih,mass,Multiset.count_nsmul,multiplicity]
    by_cases mem : r.first≤d ∧ d<r.first+r.levels
    · have c := List.count_eq_one_of_mem ((labels_order r.first r.levels).imp ne_of_lt) (labels_mem.mpr mem)
      rw [if_pos mem,Multiset.coe_count,c,Nat.mul_one]
    · have miss : d∉bag (labels r.first r.levels) := fun hd => mem (labels_mem.mp hd)
      rw [if_neg mem,Multiset.count_eq_zero_of_notMem miss,Nat.mul_zero]

theorem signed_word {s g : List Run} (size : total s=total g)
    (test : ∀ i : ℕ, i<total s → value s (total s-1-i)-value s i = -value g i) :
    diffs (word s)=(word g).map (fun d => -d) := by
  apply List.ext_getElem
  · simp [diffs,length_word,size]
  · intro i hl hr
    have ix : i<(word s).length := List.lt_length_right_of_zipWith hl
    have it : i<total s := by rwa [length_word] at ix
    simp only [diffs,List.getElem_zipWith,List.getElem_reverse,List.getElem_map,rank_word,length_word,test i it]

theorem value_at (pre : List Run) (r : Run) (post : List Run) (i : ℕ)
    (lo : total pre ≤ i) (hi : i<total pre+span r) :
    value (pre++r::post) i=r.first+((i-total pre)/r.copies:ℕ) := by
  induction pre generalizing i with
  | nil =>
    have h : i < span r := by simpa only [total,Nat.zero_add] using hi
    simp only [List.nil_append,total,Nat.sub_zero,value,if_pos h]
  | cons a rest ih =>
    change span a+total rest ≤ i at lo
    change i<span a+total rest+span r at hi
    change value (a::(rest++r::post)) i=_
    rw [value,if_neg (by omega),ih (i-span a) (by omega) (by omega),Nat.sub_sub]
    rfl

private theorem lower_first {lo hi : ℤ} {rs : List Run} (form : fit lo hi rs) {r : Run}
    (mem : r∈rs) : lo≤r.first := by
  induction rs generalizing lo with
  | nil => simp at mem
  | cons a rest ih =>
    obtain eq|later := List.mem_cons.mp mem
    · exact eq ▸ form.1
    · have bound := ih form.2.2 later
      have start := form.1
      omega

private theorem before_count {lo hi d : ℤ} {rs : List Run} (form : fit lo hi rs)
    (less : d<lo) : multiplicity d rs=0 := by
  rw [←count_word]
  exact Multiset.count_eq_zero_of_notMem (fun h => (not_le.mpr less) ((ordered form).2 _ h).1)

/-- An ordered, disjoint run contributes its own number of copies at every label it covers. -/
theorem multiplicity_at (pre : List Run) (r : Run) (post : List Run) {lo hi d : ℤ}
    (form : fit lo hi (pre++r::post)) (here : r.first≤d ∧ d<r.first+r.levels) :
    multiplicity d (pre++r::post)=r.copies := by
  induction pre generalizing lo with
  | nil =>
    change (if r.first≤d ∧ d<r.first+r.levels then r.copies else 0)+multiplicity d post=_
    rw [if_pos here,before_count form.2.2 here.2,Nat.add_zero]
  | cons a rest ih =>
    have tail := form.2.2
    have start := lower_first tail (r:=r) (by simp)
    change (if a.first≤d ∧ d<a.first+a.levels then a.copies else 0)+multiplicity d (rest++r::post)=_
    rw [if_neg (by omega),ih tail,Nat.zero_add]

end RankRuns
