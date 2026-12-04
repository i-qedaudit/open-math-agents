import KaprekarNatural

/-! Digit counts of ordinary sorted subtraction from signed differences of the interior word. -/
namespace LiftCore
open KaprekarDigits KaprekarWidth

abbrev Word := List ℤ

/-- The outer pairs consist of zero and the maximum digit B. -/
def frame (B : ℤ) (s : ℕ) (u : Word) : Word :=
  List.replicate s 0 ++ u ++ List.replicate s B

def bounded (B : ℤ) (u : Word) := ∀ d ∈ u, 1 ≤ d ∧ d ≤ B

/-- The full list includes positive differences, equal middle places, and their negatives. -/
def diffs (u : Word) := List.zipWith (· - ·) u.reverse u

/-- The representative in 1 through B, taking residue zero to B. -/
def rep (B d : ℤ) := (d - 1) % B + 1

def reduced (B : ℤ) (u : Word) := (diffs u).map (rep B)

theorem rep_bound {B : ℤ} (h : 0 < B) (d : ℤ) : 1 ≤ rep B d ∧ rep B d ≤ B := by
  unfold rep
  have l := Int.emod_nonneg (d-1) (ne_of_gt h)
  have u := Int.emod_lt_of_pos (d-1) h
  omega

theorem rep_same {B d : ℤ} (h : 1 ≤ d ∧ d ≤ B) : rep B d = d := by
  simp [rep, Int.emod_eq_of_lt (show 0 ≤ d-1 by omega) (show d-1 < B by omega)]

theorem rep_zero {B : ℤ} (h : 0 < B) : rep B 0 = B := by
  have e : ((0:ℤ)-1) % B = (B-1) % B := by simp
  unfold rep
  rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem rep_neg {B d : ℤ} (h : 1 ≤ d ∧ d < B) : rep B (-d) = B-d := by
  have e : (-d-1) % B = ((-d-1)+B) % B := by simp
  unfold rep
  rw [e, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem diffs_peel {u p z} (hp : Peel u p z) :
    diffs u = p ++ List.replicate z 0 ++ (p.reverse.map (fun d => -d)) := by
  induction hp with
  | flat a n => simp [diffs]
  | @wrap w g n a b lt inner ih =>
    have both : diffs (a :: (w ++ [b])) = (b-a) :: (diffs w ++ [a-b]) := by
      have rev : (a :: (w ++ [b])).reverse = b :: (w.reverse ++ [a]) := by simp
      simp [diffs, rev, List.zipWith_append (show w.reverse.length=w.length by simp)]
    rw [both, ih]
    simp [List.append_assoc]

private theorem gap_bounds {u p z} (hp : Peel u p z) {l r : ℤ}
    (hw : ∀ d ∈ u, l ≤ d ∧ d ≤ r) : ∀ d ∈ p, 1 ≤ d ∧ d ≤ r-l := by
  induction hp with
  | flat => simp
  | @wrap w g n a b lt inner ih =>
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    intro d hd
    rcases List.mem_cons.mp hd with rfl|mem
    · omega
    · exact ih (fun e he => hw e (by simp [he])) d mem

private theorem gap_order {u p z} (hp : Peel u p z) (ord : u.Pairwise (· ≤ ·)) :
    p.Pairwise (· ≥ ·) := by
  induction hp with
  | flat => simp
  | @wrap w g n a b lt inner ih =>
    obtain ⟨left,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨mid,_,right⟩ := List.pairwise_append.mp tail
    have bound := gap_bounds inner (l:=a) (r:=b)
        (fun d hd => ⟨left d (by simp [hd]), right d hd b (by simp)⟩)
    exact List.pairwise_cons.mpr ⟨fun d hd => (bound d hd).2, ih mid⟩

theorem inner_one {u p z} (hp : Peel u p z) (ord : u.Pairwise (· ≤ ·)) (one : 1 ∈ diffs u) :
    ∃ q, p = q ++ [1] := by
  have pos := positive_gaps hp
  rw [diffs_peel hp] at one
  have mem : (1:ℤ) ∈ p := by
    simp only [List.mem_append, List.mem_replicate, List.mem_map, List.mem_reverse] at one
    rcases one with ((h|h)|⟨x,hx,eq⟩)
    · exact h
    · omega
    · have := pos x hx
      omega
  cases eq : p.reverse with
  | nil => simp_all
  | cons a r =>
    have form : p = r.reverse ++ [a] := by simpa using congrArg List.reverse eq
    have le := gap_order hp ord
    rw [form] at le mem
    have ma : a ∈ p := by simp [form]
    have lower := pos a ma
    have upper : a ≤ 1 := by
      rcases List.mem_append.mp mem with h|h
      · exact (List.pairwise_append.mp le).2.2 1 h a (by simp)
      · simpa using le_of_eq (List.mem_singleton.mp h).symm
    exact ⟨r.reverse, by simpa [show a=1 by omega] using form⟩

theorem reduced_peel {B : ℤ} (hb : 0 < B) {u p z} (hp : Peel u p z) (valid : bounded B u) :
    reduced B u = p ++ List.replicate z B ++ p.reverse.map (fun d => B-d) := by
  have bds := gap_bounds hp valid
  have p₁ : p.map (rep B) = p := by
    simpa using List.map_congr_left (l:=p) (f:=rep B) (g:=id)
      (fun d hd => rep_same (by have := bds d hd; exact ⟨this.1,by omega⟩))
  have p₂ : p.reverse.map (fun d => rep B (-d)) = p.reverse.map (fun d => B-d) := by
    apply List.map_congr_left
    intro d hd
    have bd := bds d (List.mem_reverse.mp hd)
    exact rep_neg (by omega)
  simp only [reduced, diffs_peel hp, List.map_append, List.map_replicate, p₁, rep_zero hb,
    List.map_map, Function.comp_def, p₂]

theorem frame_order {B : ℤ} (hb : 0 < B) (s : ℕ) {u} (hu : bounded B u)
    (ord : u.Pairwise (· ≤ ·)) : (frame B s u).Pairwise (· ≤ ·) := by
  unfold frame
  simp only [List.pairwise_append]
  refine ⟨⟨List.pairwise_replicate_of_refl, ord, ?_⟩, List.pairwise_replicate_of_refl, ?_⟩
  · intro d hd e he
    have := List.eq_of_mem_replicate hd
    have := (hu e he).1
    omega
  · intro d hd e he
    have := List.eq_of_mem_replicate he
    rcases List.mem_append.mp hd with h|h
    · have := List.eq_of_mem_replicate h; omega
    · have := (hu d h).2; omega

theorem frame_valid {B : ℤ} (hb : 0 < B) (s : ℕ) {u} (hu : bounded B u) :
    KaprekarWidth.valid (B+1) (frame B s u) := by
  intro d hd
  simp only [frame, List.mem_append, List.mem_replicate] at hd
  rcases hd with (h|h)|h
  · omega
  · have := hu d h; omega
  · omega

private theorem frame_peel {B : ℤ} (hb : 0 < B) {u p z} (hp : Peel u p z) (s : ℕ) :
    Peel (frame B s u) (List.replicate s B ++ p) z := by
  induction s with
  | zero => simpa [frame] using hp
  | succ s ih =>
    have wrap := Peel.wrap 0 B hb ih
    have source : frame B (s+1) u = 0 :: (frame B s u ++ [B]) := by
      simp only [frame, List.replicate_succ (a:=(0:ℤ)), List.replicate_succ' (a:=B),
        List.cons_append, List.append_assoc]
    rw [source, List.replicate_succ, List.cons_append]
    simpa using wrap

/-- Positional subtraction on a framed core has the signed-difference histogram.
The last list entry is the most significant digit. -/
theorem subtraction {B : ℤ} (hb : 0 < B) {s : ℕ} (hs : 0 < s) {u}
    (hu : bounded B u) (ord : u.Pairwise (· ≤ ·)) (one : 1 ∈ diffs u) :
    (fixed (B+1) (frame B s u)).Perm (frame B s (reduced B u)) ∧
      ∃ tail, fixed (B+1) (frame B s u) = tail ++ [B] := by
  obtain ⟨p,z,hp⟩ := peel_sorted u ord
  obtain ⟨q, rfl⟩ := inner_one hp ord one
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have wrap := frame_peel hb hp (r+1)
  have parts : List.replicate (r+1) B ++ (q++[1]) = B :: (List.replicate r B ++ (q++[1])) := by
    rw [List.replicate_succ, List.cons_append]
  rw [parts] at wrap
  have rev : (B :: (List.replicate r B ++ (q++[1]))).reverse =
      1 :: (q.reverse ++ List.replicate (r+1) B) := by
    simp [List.replicate_succ' (a:=B), List.append_assoc]
  have actual := fixed_of_peel (by omega : 2 ≤ B+1) (frame_valid hb (r+1) hu) .rfl
    (frame_order hb (r+1) hu ord) wrap rev
  rw [actual, reduced_peel hb hp hu]
  constructor
  · apply List.perm_iff_count.mpr
    intro d
    simp [output, frame, List.map_reverse, List.count_replicate, List.count_cons,
      List.replicate_succ (a:=(0:ℤ))]
    split_ifs <;> omega
  · unfold output
    rw [List.replicate_succ' (a:=B) (n:=r)]
    refine ⟨1 :: (List.replicate r 0 ++ (q.map (fun d => B-d)) ++
        ((B-1) :: (List.replicate z B ++ (0 :: (q.reverse ++ List.replicate r B))))), ?_⟩
    simp [List.append_assoc]

end LiftCore
