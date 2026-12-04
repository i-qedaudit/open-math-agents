import LiftCore

/-! Ordered digit runs and their multisets. -/
namespace LiftBags
open LiftCore

abbrev Bag := Multiset ℤ
abbrev bag (u : Word) : Bag := (u : Multiset ℤ)
theorem bag_append (u w : Word) : bag (u++w) = bag u + bag w := rfl
theorem bag_cons (a : ℤ) (u : Word) : bag (a::u) = {a} + bag u := rfl
theorem bag_replicate (n : ℕ) (a : ℤ) : bag (List.replicate n a) = n • {a} :=
  (Multiset.nsmul_singleton a n).symm
theorem bag_map (f : ℤ → ℤ) (u : Word) : bag (u.map f) = (bag u).map f := rfl

def asc (x : Bag) : Word := x.sort (· ≤ ·)
def advance (B : ℤ) (x : Bag) : Bag := bag (reduced B (asc x))
def ready (B : ℤ) (x : Bag) := bounded B (asc x) ∧ 1 ∈ diffs (asc x)

theorem asc_order (x : Bag) : (asc x).Pairwise (· ≤ ·) := x.pairwise_sort _
@[simp] theorem bag_asc (x : Bag) : bag (asc x) = x := x.sort_eq _
theorem asc_from {u : Word} (ord : u.Pairwise (· ≤ ·)) : asc (bag u) = u :=
  (Multiset.coe_eq_coe.mp (bag_asc (bag u))).eq_of_pairwise' (asc_order _) ord
theorem ordered_repr {x : Bag} {u : Word} (ord : u.Pairwise (· ≤ ·)) (eq : bag u=x) : asc x=u :=
  eq ▸ asc_from ord

def labels (a : ℤ) : ℕ → Word
  | 0 => []
  | n+1 => a :: labels (a+1) n

@[simp] theorem labels_length (a : ℤ) (n : ℕ) : (labels a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [labels, ih]

theorem labels_mem {a d : ℤ} {n : ℕ} : d ∈ labels a n ↔ a ≤ d ∧ d < a+n := by
  induction n generalizing a with
  | zero => simp [labels]
  | succ n ih =>
    simp only [labels, List.mem_cons, ih, Nat.cast_succ]
    omega

theorem labels_order (a : ℤ) (n : ℕ) : (labels a n).Pairwise (· < ·) := by
  induction n generalizing a with
  | zero => simp [labels]
  | succ n ih =>
    exact List.pairwise_cons.mpr ⟨fun d hd => by have := (labels_mem.mp hd).1; omega, ih _⟩

theorem labels_end (a : ℤ) (n : ℕ) : labels a (n+1) = labels a n ++ [a+n] := by
  induction n generalizing a with
  | zero => simp [labels]
  | succ n ih =>
    change a :: labels (a+1) (n+1) = a :: (labels (a+1) n ++ [a+(n+1:ℕ)])
    rw [ih]
    push_cast
    ring_nf

theorem labels_join (a : ℤ) (m n : ℕ) : labels a (m+n) = labels a m ++ labels (a+m) n := by
  induction m generalizing a with
  | zero => simp [labels]
  | succ m ih =>
    rw [Nat.succ_add, labels, ih, labels, List.cons_append]
    push_cast
    congr 3
    ring

theorem reflect_labels (a c : ℤ) (n : ℕ) :
    (labels a n).reverse.map (fun d => c-d) = labels (c-a-n+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [labels_end, List.reverse_append, List.map_append, ih, labels]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.map_cons,List.map_nil,List.cons_append,
      Nat.cast_succ]
    congr 1 <;> ring_nf

def fill (k : ℤ → ℕ) (xs : Word) := xs.flatMap (fun d => List.replicate (k d) d)

theorem fill_order (k : ℤ → ℕ) {xs : Word} (h : xs.Pairwise (· ≤ ·)) :
    (fill k xs).Pairwise (· ≤ ·) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => List.pairwise_replicate_of_refl, h.imp ?_⟩
  intro a b ab d hd e he
  rwa [List.eq_of_mem_replicate hd, List.eq_of_mem_replicate he]

theorem fill_mem {k : ℤ → ℕ} {xs : Word} {d : ℤ} :
    d ∈ fill k xs ↔ d ∈ xs ∧ 0 < k d := by
  simp only [fill,List.mem_flatMap,List.mem_replicate]
  constructor
  · rintro ⟨a,ha,h,rfl⟩
    exact ⟨ha,by omega⟩
  · rintro ⟨h,p⟩
    exact ⟨d,h,by omega,rfl⟩

theorem fill_count {xs : Word} (h : xs.Nodup) (k : ℤ → ℕ) (d : ℤ) :
    (fill k xs).count d = if d ∈ xs then k d else 0 := by
  induction xs with
  | nil => simp [fill]
  | cons a xs ih =>
    obtain ⟨abs,nod⟩ := List.nodup_cons.mp h
    change (List.replicate (k a) a ++ fill k xs).count d=_
    rw [List.count_append, ih nod]
    by_cases eq : d=a
    · subst d
      simp [abs]
    · simp [List.count_replicate, eq, Ne.symm eq]

theorem fill_counts (xs : Word) (h : xs.Nodup) {e : Bag} (support : ∀ a ∈ e, a ∈ xs) :
    bag (fill (fun d => e.count d) xs) = e := by
  apply Multiset.ext.mpr
  intro d
  rw [Multiset.coe_count,fill_count h]
  split_ifs with mem
  · rfl
  · exact (Multiset.count_eq_zero_of_notMem (fun hd => mem (support d hd))).symm

theorem fill_const (q : ℕ) (xs : Word) : bag (fill (fun _ => q) xs) = q • bag xs := by
  induction xs with
  | nil => simp [fill]
  | cons a xs ih =>
    change bag (List.replicate q a ++ fill (fun _ => q) xs)=_
    rw [bag_append, bag_replicate, ih, bag_cons, smul_add]

theorem fill_sum (k l : ℤ → ℕ) (xs : Word) :
    bag (fill (fun j => k j+l j) xs) = bag (fill k xs) + bag (fill l xs) := by
  induction xs with
  | nil => simp [fill]
  | cons a xs ih =>
    change bag (List.replicate (k a+l a) a ++ fill _ xs) =
      bag (List.replicate (k a) a ++ fill k xs) + bag (List.replicate (l a) a ++ fill l xs)
    simp only [List.replicate_add,bag_append,ih]
    ac_rfl

theorem rep_congr {B a b : ℤ} (h : a ≡ b [ZMOD B]) : rep B a=rep B b := by
  have e := h.sub_right 1
  change (a-1)%B=(b-1)%B at e
  simp [rep,e]

theorem rep_mod (B d : ℤ) : rep B d ≡ d [ZMOD B] := by
  unfold rep
  simpa using (Int.mod_modEq (d-1) B).add_right 1

theorem reverse_from_sym {w : Word} {c : ℤ} (ord : w.Pairwise (· ≤ ·))
    (symm : (bag w).map (fun d => c-d)=bag w) : w.reverse=w.map (fun d => c-d) := by
  have p : w.reverse.Perm (w.map (fun d => c-d)) := Multiset.coe_eq_coe.mp (by simpa using symm.symm)
  apply p.eq_of_pairwise' (r:=(· ≥ ·))
  · exact List.pairwise_reverse.mpr ord
  · apply List.pairwise_map.mpr
    exact ord.imp (fun h => by omega)

/-- Adjacent pairs, starting with a prescribed digit immediately before the word. -/
def adjacent (c p : ℤ) : Word → Word
  | [] => []
  | d :: ds => (c-p-d) :: adjacent c d ds

theorem adjacent_zip (c p : ℤ) (w : Word) :
    adjacent c p w = List.zipWith (fun x y => c-x-y) (p::w) w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => simp [adjacent, ih]

theorem reflected_diffs {w : Word} {B c p : ℤ} (symm : w.reverse = w.map (fun d => c-d))
    (first : c-p=B) : diffs (w++[B]) = adjacent c p (w++[B]) := by
  rw [diffs, adjacent_zip]
  have rev : (w++[B]).reverse = (p::w).map (fun d => c-d) := by simp [symm,first]
  rw [rev, List.zipWith_map_left]
  have short : (List.zipWith (fun x y : ℤ => c-x-y) (p::w) (w++[B])) =
      List.zipWith (fun x y : ℤ => c-x-y) ((p::w)++[B]) (w++[B]) := by
    rw [show w++[B] = (w++[B])++[] by simp, List.zipWith_append (show (p::w).length=(w++[B]).length by simp)]
    simp
  exact short

end LiftBags
