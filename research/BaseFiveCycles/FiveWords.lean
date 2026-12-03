import FiveIndex
import KaprekarNatural

/-! Derive the six index updates directly from sorting and positional subtraction. -/
namespace FiveWords
open FiveIndex KaprekarDigits KaprekarWidth

/-- Repeated copies of a digit followed by a tail, least significant digit first. -/
def run (d : ℤ) (n : ℕ) (tail : List ℤ) := List.replicate n d ++ tail

private theorem run_append (d : ℤ) (n : ℕ) (tail out : List ℤ) :
    run d n tail ++ out=run d n (tail++out) := List.append_assoc ..
private theorem run_join (d : ℤ) (n m : ℕ) (tail : List ℤ) :
    run d n (run d m tail)=run d (n+m) tail := by simp [run,← List.append_assoc]

def row (x : Index) : List ℤ :=
  run 0 1 (run 1 x.a (run 2 x.b (run 3 x.a (run 4 (x.c+1) []))))

theorem row_valid (x : Index) : valid 5 (row x) := by
  intro d hd
  simp [row,run] at hd
  rcases hd with h|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|h <;> omega

private theorem join_sorted {d : ℤ} {n : ℕ} {tail : List ℤ} (ord : tail.Pairwise (·≤·))
    (low : ∀ x ∈ tail, d≤x) : (run d n tail).Pairwise (·≤·) := by
  apply List.pairwise_append.mpr
  exact ⟨List.pairwise_replicate_of_refl,ord,fun i hi j hj => List.eq_of_mem_replicate hi ▸ low j hj⟩

theorem row_sorted (x : Index) : (row x).Pairwise (·≤·) := by
  unfold row
  repeat' apply join_sorted
  all_goals simp [run]
  all_goals grind

theorem row_length (x : Index) : (row x).length=mass x+2 := by simp [row,run,mass]; omega

theorem row_unique {x y : Index} (p : (row x).Perm (row y)) : x=y := by
  have a := p.count_eq 1
  have b := p.count_eq 2
  have c := p.count_eq 4
  simp [row,run,List.count_replicate] at a b c
  ext <;> omega

private def shell (l h : ℤ) (n : ℕ) (w : List ℤ) := run l n (w++run h n [])

private theorem peel_shell {w p z} (hp : Peel w p z) (l h : ℤ) (lt : l<h) (n : ℕ) :
    Peel (shell l h n w) (run (h-l) n p) z := by
  induction n with
  | zero => simpa [shell,run] using hp
  | succ n ih =>
    have wrap := Peel.wrap l h lt ih
    simpa only [shell,run,List.replicate_succ (a:=l),List.replicate_succ (a:=h-l),
      List.replicate_succ' (a:=h),List.cons_append,List.append_nil,List.append_assoc] using wrap

/-- After the outer 0 and 4, three consecutive batches of positive differences remain. -/
private structure Runs where
  threes : ℕ
  twos : ℕ
  ones : ℕ
  center : ℕ
  lowTwo : ℤ
  lowOne : ℤ
  centerDigit : ℤ

private def layout (x : Index) : Runs :=
  let a := x.a
  let b := x.b
  let c := x.c
  if c<a then
    if c<b then ⟨c,a-c,c,b-c,1,2,2⟩ else ⟨c,a-c,b,c-b,1,2,3⟩
  else if c<b then ⟨a,c-a,a,b-c,2,2,2⟩
  else if c<a+b then ⟨a,c-a,a+b-c,c-b,2,2,3⟩
  else if c<2*a+b then ⟨a,b,c-a-b,2*a+b-c,2,3,3⟩
  else ⟨a,b,a,c-2*a-b,2,3,4⟩

private def source (r : Runs) :=
  shell 0 4 1 (shell 1 4 r.threes (shell r.lowTwo (r.lowTwo+2) r.twos
    (shell r.lowOne (r.lowOne+1) r.ones (run r.centerDigit r.center []))))

private def gaps (r : Runs) := run 3 r.threes (run 2 r.twos (run 1 r.ones []))

private theorem rows (x : Index) : row x=source (layout x) := by
  rcases x with ⟨a,b,c⟩
  unfold layout
  dsimp only
  split_ifs <;> simp only [row,source,shell,run_append,run_join,List.nil_append] <;>
    norm_num1 <;> simp only [run_join] <;> repeat' first | omega | apply congrArg₂ (run _) | rfl

private theorem sizes {x : Index} (h : good x) :
    let r := layout x
    0<r.ones ∧ successor x=⟨r.ones+r.threes,2*r.twos,r.center⟩ := by
  rcases x with ⟨a,b,c⟩
  simp only [good] at h
  unfold layout successor
  dsimp only
  split_ifs <;> dsimp only <;> simp only [Index.mk.injEq,and_true] <;> omega

private theorem peel_runs (r : Runs) : Peel (source r) (4::gaps r) r.center := by
  have core : Peel (run r.centerDigit r.center []) [] r.center := by simpa [run] using Peel.flat r.centerDigit r.center
  have h₁ := peel_shell core r.lowOne (r.lowOne+1) (by omega) r.ones
  have h₂ := peel_shell h₁ r.lowTwo (r.lowTwo+2) (by omega) r.twos
  have h₃ := peel_shell h₂ 1 4 (by decide) r.threes
  have h₄ := peel_shell h₃ 0 4 (by decide) 1
  simpa [source,gaps,show (3:ℤ)=4-1 by decide,run] using h₄

private def upper (r : Runs) :=
  run 1 (r.ones-1) (run 2 r.twos (run 3 r.threes [4]))

private theorem reverse_gaps (r : Runs) (pos : 0<r.ones) : (4::gaps r).reverse=1::upper r := by
  have s : List.replicate r.ones (1:ℤ)=1::List.replicate (r.ones-1) 1 := by
    conv_lhs => rw [show r.ones=(r.ones-1)+1 by omega, List.replicate_succ]
  simp only [gaps,upper,run,List.reverse_cons,List.reverse_append,List.reverse_replicate,
    List.append_nil,List.append_assoc]
  rw [s]
  rfl

/-- Positional subtraction produces this one digit word for a given index. -/
def image (x : Index) := fixed 5 (row x)

private theorem exact_word {x : Index} (h : good x) :
    image x = output 5 4 1 (gaps (layout x)) (upper (layout x)) (layout x).center := by
  apply fixed_of_peel (by decide) (row_valid x) .rfl (row_sorted x)
  · rw [rows x]
    exact peel_runs _
  · exact reverse_gaps _ (sizes h).1

private theorem out_perm (r : Runs) (pos : 0<r.ones) :
    (output 5 4 1 (gaps r) (upper r) r.center).Perm (row ⟨r.ones+r.threes,2*r.twos,r.center⟩) := by
  apply List.perm_iff_count.mpr
  intro d
  by_cases bound : 0≤d ∧ d<5
  · obtain ⟨lo,hi⟩ := bound
    interval_cases d <;> simp [output,gaps,upper,row,run,List.count_replicate] <;> omega
  · have h₀ : (0:ℤ)≠d := by omega
    have h₁ : (1:ℤ)≠d := by omega
    have h₂ : (2:ℤ)≠d := by omega
    have h₃ : (3:ℤ)≠d := by omega
    have h₄ : (4:ℤ)≠d := by omega
    simp [output,gaps,upper,row,run,List.count_replicate,h₀,h₁,h₂,h₃,h₄]

theorem word_step {x : Index} (h : good x) : (image x).Perm (row (successor x)) := by
  rw [exact_word h,(sizes h).2]
  exact out_perm _ (sizes h).1

private theorem fixed_perm {u v : List ℤ} (p : u.Perm v) : fixed 5 u = fixed 5 v := by
  have sorted_eq : sorted u=sorted v := by
    have perm : (sorted u).Perm (sorted v) := ((List.perm_insertionSort (·≤·) u).trans p).trans
      (List.perm_insertionSort (·≤·) v).symm
    have ou : (sorted u).Pairwise (·≤·) := List.pairwise_insertionSort _ _
    have ov : (sorted v).Pairwise (·≤·) := List.pairwise_insertionSort _ _
    exact perm.eq_of_pairwise' ou ov
  simp [fixed,sorted_eq,p.length_eq]

/-- A representative with the prescribed digit counts on the actual periodic orbit. -/
def member (x : Index) := image (predecessor x)

theorem member_perm {x : Index} (h : good x) : (member x).Perm (row x) := by
  have inv := inverse h
  simpa [member,inv.2.2] using word_step inv.1

theorem member_step {x : Index} (h : good x) : fixed 5 (member x)=member (successor x) := by
  change fixed 5 (member x)=image (predecessor (successor x))
  rw [previous_next h]
  exact fixed_perm (member_perm h)

theorem member_unique {x y : Index} (hx : good x) (hy : good y) (e : member x=member y) : x=y := by
  have p := (member_perm hx).symm
  rw [e] at p
  exact row_unique (p.trans (member_perm hy))

private theorem image_last {x : Index} (h : good x) : ∃ t, image x=t++[4] := by
  let r := layout x
  let start := ((5-4) :: (gaps r).map (fun d => 5-1-d)) ++ List.replicate r.center (5-1)
  let rest := run 1 (r.ones-1) (run 2 r.twos (run 3 r.threes []))
  refine ⟨start++(0::rest),?_⟩
  rw [exact_word h]
  simp [output,upper,run,start,rest,r,List.append_assoc]

def numeral (x : Index) : ℕ := Nat.ofDigits 5 ((member x).map Int.toNat)

theorem numeral_digits {x : Index} (h : good x) : KaprekarNatural.digits 5 (numeral x)=member x := by
  have validWord : valid 5 (member x) := fixed_valid (by decide : (2:ℤ)≤5) _
  have low : ∀ q∈(member x).map Int.toNat, q<5 := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
    have v := validWord d hd
    omega
  obtain ⟨t,last⟩ := image_last (inverse h).1
  change member x=t++[4] at last
  have top : ∀ ne : (member x).map Int.toNat≠[], ((member x).map Int.toNat).getLast ne≠0 := by
    simp [last]
  rw [KaprekarNatural.digits,numeral,Nat.digits_ofDigits 5 (by decide) _ low top,List.map_map]
  conv_rhs => rw [← List.map_id (member x)]
  apply List.map_congr_left
  intro d hd
  exact Int.toNat_of_nonneg (validWord d hd).1

private theorem digits_inj {u v : ℕ} (e : KaprekarNatural.digits 5 u=KaprekarNatural.digits 5 v) : u=v := by
  have eq := congrArg (List.map Int.toNat) e
  simp [KaprekarNatural.digits,List.map_map,Function.comp_def] at eq
  exact eq

theorem numeral_step {x : Index} (h : good x) : step 5 (numeral x)=numeral (successor x) := by
  apply digits_inj
  rw [KaprekarNatural.natural_step (by decide),numeral_digits h,numeral_digits (forward h).1,ordinary]
  change trim (fixed (5:ℤ) (member x))=member (successor x)
  rw [member_step h]
  obtain ⟨t,last⟩ := image_last (inverse (forward h).1).1
  change member (successor x)=t++[4] at last
  simp [trim,last]

theorem numeral_period {x : Index} (h : good x) :
    Function.minimalPeriod (step 5) (numeral x)=Function.minimalPeriod successor x := by
  have orbit (k : ℕ) : (step 5)^[k] (numeral x)=numeral (successor^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,numeral_step (iter_good h k).1]
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  change (step 5)^[k] (numeral x)=numeral x ↔ successor^[k] x=x
  rw [orbit]
  constructor
  · intro eq
    have e := congrArg (KaprekarNatural.digits 5) eq
    rw [numeral_digits (iter_good h k).1,numeral_digits h] at e
    exact member_unique (iter_good h k).1 h e
  · intro eq
    rw [eq]

/-- Every admissible odd-width base-five histogram occurs on an actual ordinary cycle. -/
theorem primitive_membership {x : Index} (h : good x) :
    ∃ m : ℕ, (KaprekarNatural.digits 5 m).Perm (row x) ∧
      0<Function.minimalPeriod (step 5) m := by
  obtain ⟨k,hk,ret⟩ := periodic h
  have pt : Function.IsPeriodicPt successor k x := ret
  exact ⟨numeral x,by rw [numeral_digits h]; exact member_perm h,by rw [numeral_period h]; exact pt.minimalPeriod_pos hk⟩

/-- Among all permutations of an admissible histogram, exactly one is a periodic integer. -/
theorem unique_primitive_member {x : Index} (h : good x) :
    ∃! m : ℕ, (KaprekarNatural.digits 5 m).Perm (row x) ∧
      0 < Function.minimalPeriod (step 5) m := by
  obtain ⟨m, hm, hp⟩ := primitive_membership h
  refine ⟨m, ⟨hm, hp⟩, ?_⟩
  intro y hy
  apply (Function.bijOn_periodicPts (step 5)).injOn
      (Function.minimalPeriod_pos_iff_mem_periodicPts.mp hy.2)
      (Function.minimalPeriod_pos_iff_mem_periodicPts.mp hp)
  apply digits_inj
  simp only [KaprekarNatural.natural_step (by decide : 2 ≤ 5), ordinary]
  exact congrArg trim (fixed_perm (hy.1.trans hm.symm))

theorem numeral_width {x : Index} (h : good x) : (Nat.digits 5 (numeral x)).length=mass x+2 := by
  have len := congrArg List.length (numeral_digits h)
  simpa [KaprekarNatural.digits,(member_perm h).length_eq,row_length] using len

theorem numeral_pos {x : Index} (h : good x) : 0<numeral x := by
  by_contra! z
  have width := numeral_width h
  rw [show numeral x=0 by omega] at width
  simp at width

end FiveWords
