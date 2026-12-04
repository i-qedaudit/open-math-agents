import LiftBags

/-! Adjacent sorted digits give two consecutive residue progressions. -/
namespace LiftRuns
open LiftCore LiftBags

theorem rep_interval {B : ℕ} (hb : 0 < B) (a : ℤ) :
    (bag (labels a B)).map (rep B) = bag (labels 1 B) := by
  apply Multiset.coe_eq_coe.mpr
  have nd := (labels_order a B).imp (fun h => ne_of_lt h)
  have inj : (List.map (rep B) (labels a B)).Nodup := by
    apply (List.nodup_map_iff_inj_on nd).mpr
    intro x hx y hy e
    have gx := labels_mem.mp hx
    have gy := labels_mem.mp hy
    have md : x ≡ y [ZMOD B] := ((rep_mod B x).symm.trans (e ▸ rep_mod B y))
    have sub := md.sub_right a
    change (x-a)%(B:ℤ)=(y-a)%(B:ℤ) at sub
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at sub
    omega
  apply (List.perm_ext_iff_of_nodup inj ((labels_order 1 B).imp (fun h => ne_of_lt h))).mpr
  intro d
  constructor
  · intro hd
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
    have bds := rep_bound (B:=(B:ℤ)) (by exact_mod_cast hb) x
    exact labels_mem.mpr (by omega)
  · intro hd
    have vd := labels_mem.mp hd
    let x := a+(d-a)%(B:ℤ)
    have l := Int.emod_nonneg (d-a) (by omega : (B:ℤ)≠0)
    have u := Int.emod_lt_of_pos (d-a) (by exact_mod_cast hb : (0:ℤ)<B)
    refine List.mem_map.mpr ⟨x,labels_mem.mpr (by dsimp [x]; omega),?_⟩
    have md : x ≡ d [ZMOD B] := by
      dsimp [x]
      simpa using (Int.mod_modEq (d-a) B).add_left a
    exact (rep_congr md).trans (rep_same (by omega))

private theorem raw_pairs (c : ℤ) (n : ℕ) :
    (bag (labels 1 n)).map (fun j => c+1-2*j) +
    (bag (labels 1 n)).map (fun j => c-2*j) = bag (labels (c-2*n) (2*n)) := by
  induction n with
  | zero => simp [labels,bag]
  | succ n ih =>
    have eq : labels (c-2*(n.succ:ℤ)) (2*n.succ) =
        (c-2*n-2) :: (c-2*n-1) :: labels (c-2*n) (2*n) := by
      rw [show 2*n.succ=(2*n+1)+1 by omega, labels, labels]
      push_cast
      ring_nf
    rw [eq,labels_end,bag_append,Multiset.map_add,Multiset.map_add,bag_cons,bag_cons]
    change (_ + {c+1-2*(1+(n:ℤ))}) + (_ + {c-2*(1+(n:ℤ))}) =
      {c-2*n-2} + ({c-2*n-1} + bag (labels (c-2*n) (2*n)))
    rw [show c+1-2*(1+(n:ℤ)) = c-2*n-1 by ring,show c-2*(1+(n:ℤ)) = c-2*n-2 by ring,← ih]
    ac_rfl

/-- Across all digits, the two full progressions cover the residue system twice. -/
theorem pair_reps {B : ℕ} (hb : 0 < B) (c : ℤ) :
    (bag (labels 1 B)).map (fun j => rep B (c+1-2*j)) +
    (bag (labels 1 B)).map (fun j => rep B (c-2*j)) = 2 • bag (labels 1 B) := by
  have h := congrArg (Multiset.map (rep B)) (raw_pairs c B)
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def] at h
  rw [h, show 2*B=B+B by omega, labels_join,bag_append,Multiset.map_add,rep_interval hb,rep_interval hb,
    two_nsmul]

private theorem adjacent_repeated (c a : ℤ) (n : ℕ) (tail : Word) :
    adjacent c a (List.replicate n a ++ tail) = List.replicate n (c-2*a) ++ adjacent c a tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, adjacent, ih, show c-a-a=c-2*a by ring]

theorem adjacent_blocks (a c : ℤ) (k : ℤ → ℕ) (n : ℕ) (tail : Word) :
    bag (adjacent c (a-1) (fill (fun j => k j+1) (labels a n) ++ tail)) =
      (bag (labels a n)).map (fun j => c+1-2*j) +
      (bag (fill k (labels a n))).map (fun j => c-2*j) +
      bag (adjacent c (a+n-1) tail) := by
  induction n generalizing a with
  | zero => simp [labels,fill,bag]
  | succ n ih =>
    change bag (adjacent c (a-1) ((List.replicate (k a+1) a ++
        fill (fun j => k j+1) (labels (a+1) n)) ++ tail)) = _
    rw [List.replicate_succ, List.cons_append,List.cons_append,adjacent,List.append_assoc,adjacent_repeated]
    have sub := ih (a+1)
    rw [show a+1-1=a by ring] at sub
    simp only [labels,bag_cons,bag_append,Multiset.map_add,Multiset.map_singleton,sub]
    change _ = (_ + _) + ((bag (List.replicate (k a) a ++ fill k (labels (a+1) n))).map _) + _
    simp only [bag_append,Multiset.map_add,bag_replicate,Multiset.map_nsmul,Multiset.map_singleton]
    push_cast
    rw [show c-(a-1)-a=c+1-2*a by ring, show a+1+n-1=a+((n:ℤ)+1)-1 by ring]
    ac_rfl

end LiftRuns
