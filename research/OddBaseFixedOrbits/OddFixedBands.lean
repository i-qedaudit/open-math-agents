import FixedTransport

/-! The first c entries in each consecutive run are paired with the preceding digit. -/
namespace OddFixedBands
open LiftCore LiftBags LiftFamily LiftTail FixedTransport

private theorem zip_blocks (F : ℤ → ℤ → ℤ) (a b : ℤ) (n : ℕ) (u v : Word) :
    List.zipWith F (List.replicate n a++u) (List.replicate n b++v) =
      List.replicate n (F a b) ++ List.zipWith F u v := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih]

theorem blocks (B j : ℤ) (k : ℤ → ℕ) (c n : ℕ) :
    let w := fill (fun d => c+k d) (labels j n)
    bag (List.zipWith (fun p d => B-p-d) (List.replicate c (j-1)++w) (w++List.replicate c (j+n))) =
      c • (bag (labels j (n+1))).map (fun d => B+1-2*d) +
      (bag (fill k (labels j n))).map (fun d => B-2*d) := by
  induction n generalizing j with
  | zero =>
    simp [fill,labels,bag_replicate,show B-(j-1)-j=B+1-2*j by ring]
  | succ n ih =>
    let v := fill (fun d => c+k d) (labels (j+1) n)
    let tail := List.replicate c (j+(n+1:ℕ))
    let F := fun p d : ℤ => B-p-d
    have i := ih (j+1)
    dsimp only at i ⊢
    have ep : j+((n+1:ℕ):ℤ)=j+1+n := by push_cast; ring
    have h : bag (List.zipWith F (List.replicate c j++v) (v++tail)) =
        c • (bag (labels (j+1) (n+1))).map (fun d => B+1-2*d) +
        (bag (fill k (labels (j+1) n))).map (fun d => B-2*d) := by
      simpa only [F,v,tail,ep,add_sub_cancel_right] using i
    change bag (List.zipWith F (List.replicate c (j-1)++(List.replicate (c+k j) j++v))
      ((List.replicate (c+k j) j++v)++tail)) = _
    have left : List.replicate (c+k j) j++v = List.replicate (k j) j++(List.replicate c j++v) := by
      rw [Nat.add_comm,List.replicate_add,List.append_assoc]
    have right : (List.replicate (c+k j) j++v)++tail = List.replicate c j++(List.replicate (k j) j++(v++tail)) := by
      simp only [List.replicate_add,List.append_assoc]
    rw [right,left,zip_blocks,zip_blocks,bag_append,bag_append,bag_replicate,bag_replicate,h]
    change _ = c • (bag (j::labels (j+1) (n+1))).map (fun d => B+1-2*d) +
      (bag (List.replicate (k j) j++fill k (labels (j+1) n))).map (fun d => B-2*d)
    simp only [bag_cons,bag_append,bag_replicate,Multiset.map_nsmul,
      Multiset.map_add,Multiset.map_singleton,smul_add,F]
    rw [show B-(j-1)-j=B+1-2*j by ring,show B-j-j=B-2*j by ring]
    abel

theorem transition {B c : ℕ} (hb : 2 ≤ B) (even : B%2=0) (hc : 0 < c) {e : Bag}
    (loc : inside B e) (symm : symmetric B e) :
    ready B (c • full B+e) ∧ advance B (c • full B+e)=c • crossings B+e.map (move B) := by
  let k := fun j : ℤ => e.count j
  let w := fill (fun j => c+k j) (lower B)
  let src := w++List.replicate c (B:ℤ)
  have counted : bag (fill k (lower B))=e := fill_counts _ ((labels_order 1 (B-1)).imp ne_of_lt)
    (fun d hd => (lower_mem (by omega) d).mpr (loc d hd))
  have wb : bag w=c • interior B+e := by
    change bag (fill (fun j => (fun _ => c) j+k j) (lower B))=_
    rw [fill_sum,fill_const,counted]
  have bd {d : ℤ} (hd : d∈w) : 1 ≤ d ∧ d<B := (lower_mem (by omega) d).mp (fill_mem.mp hd).1
  have wo : w.Pairwise (· ≤ ·) := fill_order _ ((labels_order ..).imp le_of_lt)
  have ord : src.Pairwise (· ≤ ·) := List.pairwise_append.mpr ⟨wo,List.pairwise_replicate_of_refl,
    fun d hd l hl => (List.eq_of_mem_replicate hl) ▸ (bd hd).2.le⟩
  have bounds : bounded B src := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · have := bd h; omega
    · have := List.eq_of_mem_replicate h; omega
  have split : full B=interior B+{(B:ℤ)} := by rw [full,lower_end (by omega),bag_append]; rfl
  have srcEq : bag src=c • full B+e := by
    change bag (w++List.replicate c (B:ℤ))=_
    rw [bag_append,bag_replicate,wb,split,smul_add]; ac_rfl
  have reflected : (bag w).map (fun j => (B:ℤ)-j)=bag w := calc
    _ = (bag w).map (negDigit B) := Multiset.map_congr rfl (fun j hj => (rep_neg (bd hj)).symm)
    _ = bag w := by rw [wb,Multiset.map_add,Multiset.map_nsmul,
      show (interior B).map (negDigit B)=_ from interior_sym (by omega),
      show e.map (negDigit B)=_ from symm]
  have rev : src.reverse=(List.replicate c (0:ℤ)++w).map (fun d => (B:ℤ)-d) := by
    simp [src,reverse_from_sym wo reflected]
  let f := fun j : ℤ => (B:ℤ)+1-2*j
  let g := fun j : ℤ => (B:ℤ)-2*j
  have raw : bag (diffs src)=c • (full B).map f+e.map g := by
    rw [diffs,rev,List.zipWith_map_left]
    have run := blocks (B:ℤ) 1 k c (B-1)
    change bag (fill k (labels 1 (B-1)))=e at counted
    simpa only [sub_self,lower,w,src,show (1:ℤ)+(B-1:ℕ)=(B:ℤ) by omega,
      show B-1+1=B by omega,full,f,g,counted] using run
  have one : (1:ℤ)∈diffs src := by
    change (1:ℤ)∈bag (diffs src)
    rw [raw]
    apply Multiset.mem_add.mpr ∘ Or.inl
    refine Multiset.mem_nsmul.mpr ⟨hc.ne',?_⟩
    exact Multiset.mem_map.mpr ⟨(B/2:ℕ),labels_mem.mpr (by omega),by dsimp [f]; omega⟩
  rw [ready,advance,ordered_repr ord srcEq]
  refine ⟨⟨bounds,one⟩,?_⟩
  rw [reduced,bag_map,raw,Multiset.map_add,Multiset.map_nsmul,Multiset.map_map,Multiset.map_map]
  exact congrArg (c • (full B).map (rep B ∘ f) + ·) (congrArg (fun h => e.map h) (funext (move_shift B)))

end OddFixedBands
