import LiftCore

/-! Odd multiplication of the maximum digit preserves reduced Kaprekar subtraction. -/
namespace LiftLayers
open LiftCore KaprekarWidth

/-- Repeat a core in disjoint ascending blocks of B digit labels. -/
def layers (B : ℤ) (t : ℕ) (u : Word) : Word :=
  (List.finRange t).flatMap (fun j => u.map (fun a => (j.val:ℤ)*B+a))

theorem layers_bound {B : ℤ} (hb : 0 < B) {t : ℕ} {u} (hu : bounded B u) :
    bounded (t*B) (layers B t u) := by
  intro d hd
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp hd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  have va := hu a ha
  have lo : 0 ≤ (j.val:ℤ)*B := by positivity
  have hi : ((j.val:ℤ)+1)*B ≤ (t:ℤ)*B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) (by omega)
  constructor <;> nlinarith

theorem layers_order {B : ℤ} (hb : 0 < B) {t : ℕ} {u} (hu : bounded B u)
    (ord : u.Pairwise (· ≤ ·)) : (layers B t u).Pairwise (· ≤ ·) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_map.mpr
    exact ord.imp (fun h => by omega)
  · apply (List.pairwise_lt_finRange t).imp
    intro i j lt d hd e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp he
    have va := hu a ha
    have vb := hu b hb'
    have span : ((i.val:ℤ)+1)*B ≤ (j.val:ℤ)*B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast lt) (by omega)
    nlinarith

theorem layers_perm (B : ℤ) (t : ℕ) {u w : Word} (p : u.Perm w) :
    (layers B t u).Perm (layers B t w) :=
  List.Perm.flatMap_left _ (fun j _ => p.map (fun a => (j.val:ℤ)*B+a))

private theorem zip_blocks {ι α β γ} (f : α → β → γ) (l : List ι)
    (g : ι → List α) (h : ι → List β) (len : ∀ j, (g j).length=(h j).length) :
    List.zipWith f (l.flatMap g) (l.flatMap h) = l.flatMap (fun j => List.zipWith f (g j) (h j)) := by
  induction l with
  | nil => rfl
  | cons j js ih => simp [List.zipWith_append (len j), ih]

theorem diffs_layers (B : ℤ) (t : ℕ) (u : Word) :
    diffs (layers B t u) = (List.finRange t).flatMap (fun j =>
      (diffs u).map (fun d => ((t:ℤ)-1-2*j.val)*B+d)) := by
  have rev : (layers B t u).reverse = (List.finRange t).flatMap (fun j =>
      u.reverse.map (fun a => (j.rev.val:ℤ)*B+a)) := by
    simp [layers, List.reverse_flatMap, List.finRange_reverse, List.flatMap_map, List.map_reverse, Function.comp_def]
  rw [diffs, rev, layers, zip_blocks _ _ _ _ (fun _ => by simp)]
  apply congrArg (fun f => (List.finRange t).flatMap f)
  funext j
  simp only [diffs, List.zipWith_map, List.map_zipWith]
  apply congrArg (fun f : ℤ → ℤ → ℤ => List.zipWith f u.reverse u)
  funext a b
  have r : (j.rev.val:ℤ) = t-1-j.val := by rw [Fin.val_rev]; have := j.isLt; omega
  rw [r]
  ring

theorem layers_one (B : ℤ) (h : ℕ) {u : Word} (one : 1 ∈ diffs u) :
    1 ∈ diffs (layers B (2*h+1) u) := by
  rw [diffs_layers]
  let j : Fin (2*h+1) := ⟨h,by omega⟩
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨1,one,?_⟩⟩
  dsimp only [j]
  push_cast
  ring

/-- Residues in a block agree with the representative computed in the original base. -/
theorem rep_block {B t : ℤ} (hb : 0 < B) (ht : 0 < t) (q d : ℤ) :
    rep (t*B) (q*B+d) = (((d-1)/B+q)%t)*B + rep B d := by
  let a := (d-1)%B
  let k := (d-1)/B+q
  have al : 0 ≤ a := Int.emod_nonneg _ (ne_of_gt hb)
  have ah : a < B := Int.emod_lt_of_pos _ hb
  have kl : 0 ≤ k%t := Int.emod_nonneg _ (ne_of_gt ht)
  have kh : k%t < t := Int.emod_lt_of_pos _ ht
  have lo : 0 ≤ k%t*B+a := add_nonneg (mul_nonneg kl (le_of_lt hb)) al
  have hi : k%t*B+a < t*B := calc
    _ < (k%t+1)*B := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hb)
  have eq : q*B+d-1 = k%t*B+a+(t*B)*(k/t) := calc
    _ = a+B*k := by dsimp [a,k]; nlinarith only [Int.emod_add_mul_ediv (d-1) B]
    _ = a+B*(k%t+t*(k/t)) := by rw [Int.emod_add_mul_ediv]
    _ = _ := by ring
  change (q*B+d-1)%(t*B)+1 = k%t*B+(a+1)
  rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo hi]
  ring

private def slot (t : ℕ) (ht : 0 < t) (q : ℤ) (j : Fin t) : Fin t :=
  let z := (q-2*(j.val:ℤ))%(t:ℤ)
  have l : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have u : z < t := Int.emod_lt_of_pos _ (by omega)
  ⟨z.toNat,by omega⟩

private theorem slot_value {t : ℕ} (ht : 0 < t) (q : ℤ) (j : Fin t) :
    ((slot t ht q j).val:ℤ) = (q-2*(j.val:ℤ))%(t:ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem slot_inj (h : ℕ) (q : ℤ) :
    Function.Injective (slot (2*h+1) (by omega) q) := by
  intro i j eq
  have val := congrArg (fun w : Fin (2*h+1) => (w.val:ℤ)) eq
  simp only [slot_value] at val
  have md : q-2*(i.val:ℤ) ≡ q-2*(j.val:ℤ) [ZMOD (2*h+1:ℕ)] := val
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp md
  push_cast at hw
  have di : (i.val:ℤ) ≡ (j.val:ℤ) [ZMOD (2*h+1:ℕ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(i.val:ℤ)-j.val-((h:ℤ)+1)*w,?_⟩
    push_cast
    linear_combination -((h:ℤ)+1)*hw
  change (i.val:ℤ)%(2*h+1:ℕ)=(j.val:ℤ)%(2*h+1:ℕ) at di
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)] at di
  exact Fin.ext (by exact_mod_cast di)

private theorem fiber {B : ℤ} (hb : 0 < B) (h : ℕ) (d : ℤ) :
    ((List.finRange (2*h+1)).map (fun j => rep ((2*h+1:ℕ)*B)
      (((2*h+1:ℕ)-1-2*(j.val:ℤ))*B+d))).Perm
    ((List.finRange (2*h+1)).map (fun j => (j.val:ℤ)*B+rep B d)) := by
  let t := 2*h+1
  have pos : 0 < t := by dsimp [t]; omega
  let q := (d-1)/B+(t:ℤ)-1
  let f := slot t pos q
  have inj : Function.Injective f := slot_inj h q
  have p : ((List.finRange t).map f).Perm (List.finRange t) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange t).map inj) (List.nodup_finRange t)).mpr
    intro j
    simp [List.mem_finRange, Finite.surjective_of_injective inj j]
  have e (j : Fin t) : rep (t*B) (((t:ℤ)-1-2*(j.val:ℤ))*B+d) = ((f j).val:ℤ)*B+rep B d := by
    rw [rep_block hb (by omega), show ((f j).val:ℤ) = _ from slot_value pos q j]
    congr 3
    dsimp [q]
    ring
  simpa only [List.map_map,Function.comp_def,← e] using p.map (fun j => (j.val:ℤ)*B+rep B d)

private theorem transpose_blocks {α β γ} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap (fun x => ys.map (f x))).Perm (ys.flatMap (fun y => xs.map (fun x => f x y))) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_cons]
    exact (ih.append_left _).trans (List.map_append_flatMap_perm ys (f x) _)

theorem reduced_layers {B : ℤ} (hb : 0 < B) (h : ℕ) (u : Word) :
    (reduced ((2*h+1:ℕ)*B) (layers B (2*h+1) u)).Perm (layers B (2*h+1) (reduced B u)) := by
  unfold reduced
  rw [diffs_layers,List.map_flatMap]
  simp only [List.map_map, Function.comp_def, layers]
  apply (transpose_blocks _ _ _).trans
  apply (List.Perm.flatMap_left (diffs u) (fun d _ => fiber hb h d)).trans
  exact (transpose_blocks _ _ _).symm

end LiftLayers
