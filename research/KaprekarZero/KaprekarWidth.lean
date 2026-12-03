import KaprekarDigits

/-! Fixed-width and ordinary Kaprekar subtraction in arbitrary integer bases.
Digits are stored least significant first throughout. -/
namespace KaprekarWidth
open KaprekarDigits

def valid (B : ℤ) (w : List ℤ) := ∀ x ∈ w, 0 ≤ x ∧ x < B

def places (B : ℤ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, x => x % B :: places B n (x / B)

def sorted (w : List ℤ) := w.insertionSort (· ≤ ·)

/-- Sort both ways, subtract the two values, and retain the input width. -/
def fixed (B : ℤ) (w : List ℤ) : List ℤ :=
  places B w.length (value B (sorted w) - value B (sorted w).reverse)

/-- Discard all leading zeroes. The empty list represents zero. -/
def trim (w : List ℤ) := (w.reverse.dropWhile (· == 0)).reverse

def ordinary (B : ℤ) (w : List ℤ) := trim (fixed B w)

/-- Total distance to a single repeated digit. -/
def cost (j : ℤ) (w : List ℤ) := (w.map fun x => |x-j|).sum

def near (w : List ℤ) := ∃ j, cost j w ≤ 1

@[simp] theorem cost_nil (j : ℤ) : cost j [] = 0 := rfl
@[simp] theorem cost_cons (j x : ℤ) (w : List ℤ) :
    cost j (x::w) = |x-j| + cost j w := rfl
@[simp] theorem cost_append (j : ℤ) (u v : List ℤ) :
    cost j (u++v) = cost j u + cost j v := by simp [cost]
theorem cost_nonneg (j : ℤ) (w : List ℤ) : 0 ≤ cost j w := by
  induction w with
  | nil => simp
  | cons x w ih => exact add_nonneg (abs_nonneg _) ih
theorem cost_perm {w v : List ℤ} (p : w.Perm v) (j : ℤ) :
    cost j w = cost j v := (p.map _).sum_eq
@[simp] theorem cost_same (j : ℤ) (n : ℕ) : cost j (List.replicate n j) = 0 := by
  simp [cost]
theorem near_perm {w v : List ℤ} (p : w.Perm v) : near w ↔ near v := by
  simp only [near, cost_perm p]

private theorem cost_zero {w : List ℤ} {j : ℤ} (h : cost j w=0) :
    w=List.replicate w.length j := by
  apply List.eq_replicate_length.mpr
  intro d hd
  induction w with
  | nil => simp at hd
  | cons a l ih =>
    have tail := cost_nonneg j l
    have a₀ := abs_nonneg (a-j)
    rw [cost_cons] at h
    rcases List.mem_cons.mp hd with rfl|member
    · have eq : |d-j|=0 := by omega
      exact sub_eq_zero.mp (abs_eq_zero.mp eq)
    · exact ih (by omega) member

private theorem cost_one_shape {w : List ℤ} {j : ℤ} (h : cost j w≤1) :
    w=List.replicate w.length j ∨ ∃ e n, |e-j|=1 ∧ w.Perm (e::List.replicate n j) := by
  induction w with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rw [cost_cons] at h
    have tail := cost_nonneg j l
    by_cases same : a=j
    · subst a
      simp only [sub_self,abs_zero,zero_add] at h
      rcases ih h with flat|⟨e,n,dist,p⟩
      · exact Or.inl (congrArg (j :: ·) flat)
      · exact Or.inr ⟨e,n+1,dist,(p.cons j).trans (List.Perm.swap _ _ _)⟩
    · have pos := abs_pos.mpr (sub_ne_zero.mpr same)
      have eq := cost_zero (j:=j) (w:=l) (by omega)
      exact Or.inr ⟨a,l.length,by omega,(eq ▸ List.Perm.refl _ : (a::l).Perm (a::List.replicate l.length j))⟩

/-- The distance formulation is exactly a constant digit word or a single exceptional digit one unit away. -/
theorem near_iff (w : List ℤ) :
    near w ↔ ∃ j, w=List.replicate w.length j ∨ ∃ e n, |e-j|=1 ∧ w.Perm (e::List.replicate n j) := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j,cost_one_shape h⟩
  · rintro ⟨j,flat|⟨e,n,dist,p⟩⟩
    · refine ⟨j,?_⟩
      calc cost j w = cost j (List.replicate w.length j) := congrArg _ flat
           _ ≤ 1 := by simp
    · exact ⟨j,by rw [cost_perm p]; simp [dist]⟩

theorem places_length (B x : ℤ) (n : ℕ) : (places B n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [places, ih]
@[simp] theorem fixed_length (B : ℤ) (w : List ℤ) : (fixed B w).length=w.length :=
  places_length _ _ _

theorem places_value (B : ℤ) (hb : 2 ≤ B) (w : List ℤ) (h : valid B w) :
    places B w.length (value B w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    have div : (a + B * value B w) / B = value B w := by
      rw [Int.add_mul_ediv_left _ _ (by omega : B ≠ 0), Int.ediv_eq_zero_of_lt ha.1 ha.2, zero_add]
    have mod : (a + B * value B w) % B = a := by
      simp [Int.emod_eq_of_lt ha.1 ha.2]
    simpa [places,mod,div] using congrArg (a :: ·) ht

theorem fixed_valid {B : ℤ} (hb : 2 ≤ B) (w : List ℤ) : valid B (fixed B w) := by
  suffices h : ∀ n x, valid B (places B n x) from h _ _
  intro n
  induction n with
  | zero => simp [places,valid]
  | succ n ih =>
    intro x d hd
    rcases List.mem_cons.mp hd with rfl | ht
    · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    · exact ih _ _ ht

private theorem sorted_perm (w : List ℤ) : (sorted w).Perm w := List.perm_insertionSort _ _
private theorem sorted_order (w : List ℤ) : (sorted w).Pairwise (· ≤ ·) :=
  List.pairwise_insertionSort _ _

inductive Description (B : ℤ) (w : List ℤ) : List ℤ → Prop
  | flat (j : ℤ) (n : ℕ) (p : w.Perm (List.replicate n j)) :
      Description B w (List.replicate n 0)
  | sub (s : List ℤ) (p : w.Perm s) (order : s.Pairwise (· ≤ ·))
      (a b : ℤ) (t u : List ℤ) (z : ℕ) (hp : Peel s (a::t) z)
      (rev : (a::t).reverse = b::u) : Description B w (output B a b t u z)

private theorem peel_flat {s z} (hp : Peel s [] z) : ∃ j, s=List.replicate z j := by
  cases hp with
  | flat j => exact ⟨j,rfl⟩

private theorem places_zero {B : ℤ} (_hb : 2 ≤ B) (n : ℕ) :
    places B n 0=List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [places,List.replicate_succ,ih]

/-- Digit descriptions below apply to the actual positional subtraction in `fixed`. -/
theorem describe {B : ℤ} (hb : 2 ≤ B) (w : List ℤ) (hw : valid B w) :
    Description B w (fixed B w) := by
  let s := sorted w
  have p : w.Perm s := (sorted_perm w).symm
  have ord : s.Pairwise (· ≤ ·) := sorted_order w
  have vs : valid B s := fun x hx => hw x (p.mem_iff.mpr hx)
  obtain ⟨v,z,hp⟩ := peel_sorted s ord
  cases v with
  | nil =>
    obtain ⟨j,same⟩ := peel_flat hp
    have ln := p.length_eq
    rw [same,List.length_replicate] at ln
    change Description B w (places B w.length (value B s - value B s.reverse))
    rw [same,List.reverse_replicate,sub_self,ln,places_zero hb]
    exact .flat j z (same ▸ p)
  | cons a t =>
    cases rev : (a::t).reverse with
    | nil => have h := congrArg List.length rev; simp at h
    | cons b u =>
      have h := hp.within B vs
      have vo := output_digits hb h rev (n:=z)
      have ln := p.length_eq.trans hp.length_eq
      have lr := congrArg List.length rev
      simp at lr
      have width : w.length=(output B a b t u z).length := by
        simp [output] at *
        omega
      change Description B w (places B w.length (value B s - value B s.reverse))
      rw [ordinary_subtraction B hp rev, width, places_value B hb _ vo]
      exact .sub s p ord a b t u z hp rev

theorem peel_cost {s v z} (hp : Peel s v z) (j : ℤ) : v.sum ≤ cost j s := by
  induction hp with
  | flat a n => simpa using cost_nonneg j (List.replicate n a)
  | wrap a b lt hp ih =>
    simp only [cost_cons,cost_append,cost_nil,add_zero,List.sum_cons]
    have l := neg_le_abs (a-j)
    have r := le_abs_self (b-j)
    omega

theorem positive_gaps {s v z} (hp : Peel s v z) : ∀ x ∈ v, 1 ≤ x := by
  induction hp with
  | flat => simp
  | wrap a b lt hp ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|ht
    · omega
    · exact ih _ ht

private theorem length_le_sum (l : List ℤ) (pos : ∀ x ∈ l, 1 ≤ x) :
    (l.length : ℤ) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have head := pos a (by simp)
    have tail := ih (fun x hx => pos x (by simp [hx]))
    simp
    omega

theorem near_gaps {s a t z} (hp : Peel s (a::t) z) (h : near s) :
    a=1 ∧ t=[] := by
  obtain ⟨j,hj⟩ := h
  have gap := hp |> positive_gaps
  have s₁ := peel_cost hp j
  have s₂ := length_le_sum t (fun x hx => gap x (by simp [hx]))
  have a₁ := gap a (by simp)
  simp only [List.sum_cons] at s₁
  have lt : t.length=0 := by omega
  have emp : t=[] := List.length_eq_zero_iff.mp lt
  simp [emp] at *
  omega

theorem single_near {s a z} (hp : Peel s [a] z) (ord : s.Pairwise (· ≤ ·))
    (ha : a=1) : near s := by
  cases hp with
  | wrap l r lt inner =>
    cases inner with
    | flat c =>
      have lr : r-l=1 := ha
      cases z with
      | zero => exact ⟨l,by simp [abs_of_nonneg (show 0≤r-l by omega)]; omega⟩
      | succ n =>
        obtain ⟨left,tail⟩ := List.pairwise_cons.mp ord
        have mid : c ∈ List.replicate (n+1) c := by simp
        have lo := left c (List.mem_append_left _ mid)
        have hi := (List.pairwise_append.mp tail).2.2 c mid r (by simp)
        have lc : l=c ∨ r=c := by omega
        rcases lc with rfl|rfl
        · exact ⟨l,by simp [lr]⟩
        · exact ⟨r,by simp [show l-r = -1 by omega]⟩

private theorem abs_bounds (x : ℤ) : -|x| ≤ x ∧ x ≤ |x| := abs_le.mp (le_refl |x|)

/-- Two or more positive gaps supply two disjoint digit pairs with sums B and B-2. -/
theorem several_far (B a b : ℤ) (v : List ℤ) (z : ℕ) :
    ¬ near (output B a b (v++[b]) (v.reverse++[a]) z) := by
  rintro ⟨j,h⟩
  simp only [output, List.map_append,List.map_cons,List.map_nil,cost_cons,cost_append,
    cost_nil,add_zero] at h
  have c₁ := cost_nonneg j (v.map fun x => B-1-x)
  have c₂ := cost_nonneg j v.reverse
  have c₃ := cost_nonneg j (List.replicate z (B-1))
  have p₁ := abs_bounds (B-a-j)
  have p₂ := abs_bounds (a-j)
  have p₃ := abs_bounds (B-1-b-j)
  have p₄ := abs_bounds (b-1-j)
  omega

/-- A single gap of size at least two gives a non-near word at the regular widths. -/
theorem single_far {B a : ℤ} {z : ℕ} (ha : 2 ≤ a) (hh : a<B) (hz : 0<z)
    (ex : B ≠ 3 ∨ z ≠ 1) : ¬ near (output B a a [] [] z) := by
  rintro ⟨j,h⟩
  have A := abs_bounds (B-a-j)
  have C := abs_bounds (B-1-j)
  have E := abs_bounds (a-1-j)
  cases z with
  | zero => omega
  | succ z =>
    cases z with
    | zero =>
      simp [output, List.replicate_succ] at h
      omega
    | succ z =>
      simp only [output,List.map_nil,List.replicate_succ,cost_append,cost_cons,cost_nil,add_zero] at h
      have s := cost_nonneg j (List.replicate z (B-1))
      omega

private theorem trim_last (w : List ℤ) (j : ℤ) (hj : j ≠ 0) :
    trim (w++[j]) = w++[j] := by simp [trim,hj]


@[simp] private theorem trim_zeros (n : ℕ) : trim (List.replicate n 0)=[] := by
  simp [trim]

theorem flat_fixed {B : ℤ} (hb : 2 ≤ B) (j : ℤ) (n : ℕ) :
    fixed B (List.replicate n j) = List.replicate n 0 := by
  have s := List.perm_replicate.mp (sorted_perm (List.replicate n j))
  simp [fixed, s, places_zero hb]

/-- The only possible nonzero output with a leading zero has this digit word. -/
def shortWord (B : ℤ) (z : ℕ) := List.replicate (z+1) (B-1) ++ [0]

private theorem output_one (B : ℤ) (z : ℕ) :
    output B 1 1 [] [] z=shortWord B z := by
  simp [output,shortWord,List.replicate_succ]

theorem trim_short {B : ℤ} (hb : 2 ≤ B) (z : ℕ) :
    trim (shortWord B z)=List.replicate (z+1) (B-1) := by
  unfold shortWord trim
  rw [List.reverse_append,List.reverse_replicate]
  simp only [List.reverse_singleton,List.singleton_append]
  rw [List.replicate_succ]
  simp [show B-1≠0 by omega]
  rw [← List.replicate_succ',List.replicate_succ]

private theorem trim_several (B a b : ℤ) (v : List ℤ) (z : ℕ) (ha : a ≠ 0) :
    trim (output B a b (v++[b]) (v.reverse++[a]) z)=output B a b (v++[b]) (v.reverse++[a]) z := by
  unfold output
  rw [← List.cons_append (a:=b-1) (as:=v.reverse) (bs:=[a]), ← List.append_assoc]
  exact trim_last _ a ha

theorem near_output {B : ℤ} (hb : 2 ≤ B) {w : List ℤ}
    (v : valid B w) (h : near w) :
    fixed B w=List.replicate w.length 0 ∨ ∃ z, fixed B w=shortWord B z := by
  generalize eq : fixed B w = out
  have step := eq ▸ describe hb w v
  cases step with
  | flat j n p =>
    left
    have ln := p.length_eq
    simp only [List.length_replicate] at ln
    rw [ln]
  | sub s p ord a b t u z hp rev =>
    obtain ⟨rfl,rfl⟩ := near_gaps hp ((near_perm p).mp h)
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons.injEq] at rev
    obtain ⟨rfl,rfl⟩ := rev
    exact Or.inr ⟨z,output_one B z⟩

theorem near_reaches_zero {B : ℤ} (hb : 2 ≤ B) {w : List ℤ}
    (v : valid B w) (h : near w) : ordinary B (ordinary B w)=[] := by
  rcases near_output hb v h with flat|⟨z,short⟩
  · change trim (fixed B (trim (fixed B w))) = []
    rw [flat,trim_zeros]
    rfl
  · simp [ordinary,short,trim_short hb,flat_fixed hb]

/-- Every non-near input retains its width and remains non-near outside the one ternary exception. -/
theorem far_step {B : ℤ} (hb : 2 ≤ B) {w : List ℤ} (v : valid B w) (h : ¬near w)
    (len : 3 ≤ w.length) (ex : B ≠ 3 ∨ w.length ≠ 3) :
    ¬near (fixed B w) ∧ trim (fixed B w)=fixed B w := by
  generalize eq : fixed B w = out
  have step := eq ▸ describe hb w v
  cases step with
  | flat j n p =>
    exact (h ((near_perm p).mpr ⟨j,by simp⟩)).elim
  | sub s p ord a b t u z hp rev =>
    have sizes := p.length_eq.trans hp.length_eq
    have bounds := hp.within B (fun d hd => v d (p.mem_iff.mpr hd))
    have va := bounds a (by simp)
    induction t using List.reverseRecOn with
    | nil =>
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons.injEq] at rev
      obtain ⟨rfl,rfl⟩ := rev
      have large : 2≤a := by
        by_contra! small
        exact h ((near_perm p).mpr (single_near hp ord (by omega)))
      simp only [List.length_cons,List.length_nil] at sizes
      refine ⟨single_far large va.2 (by omega) (by omega),?_⟩
      exact trim_last _ _ (by omega)
    | append_singleton t last _ =>
      have e : last=b ∧ t.reverse++[a]=u := by simpa using rev
      rw [← e.1,← e.2]
      exact ⟨several_far B a last t z,trim_several B a last t z (by omega)⟩

theorem far_iterate {B : ℤ} (hb : 2 ≤ B) {w : List ℤ} (v : valid B w)
    (h : ¬near w) (len : 3 ≤ w.length) (ex : B ≠ 3 ∨ w.length ≠ 3) (k : ℕ) :
    ¬near ((ordinary B)^[k] w) ∧ ((ordinary B)^[k] w).length=w.length ∧
    valid B ((ordinary B)^[k] w) := by
  induction k with
  | zero => exact ⟨h,rfl,v⟩
  | succ k ih =>
    obtain ⟨far,width,good⟩ := ih
    obtain ⟨safe,same⟩ := far_step hb good far (by omega) (by omega)
    rw [Function.iterate_succ_apply',ordinary,same]
    exact ⟨safe,(fixed_length _ _).trans width,fixed_valid hb _⟩

/-- At every width of at least three except ternary width three, the ordinary zero basin
consists exactly of constant words and words with one adjacent outlying digit. -/
theorem zero_basin {B : ℤ} (hb : 2 ≤ B) (w : List ℤ) (v : valid B w)
    (len : 3 ≤ w.length) (ex : B ≠ 3 ∨ w.length ≠ 3) :
    (∃ k : ℕ, (ordinary B)^[k] w=[]) ↔ near w := by
  constructor
  · rintro ⟨k,hk⟩
    by_contra far
    have width := (far_iterate hb v far len ex k).2.1
    rw [hk] at width
    simp only [List.length_nil] at width
    omega
  · intro nearw
    exact ⟨2,near_reaches_zero hb v nearw⟩

/-- In the exceptional case every three-digit ternary word reaches zero. -/
theorem ternary_three (w : List ℤ) (v : valid 3 w) (len : w.length=3) :
    (ordinary 3)^[3] w=[] := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp len
  obtain ⟨a,b⟩ := v x (by simp)
  obtain ⟨c,d⟩ := v y (by simp)
  obtain ⟨e,f⟩ := v z (by simp)
  interval_cases x <;> interval_cases y <;> interval_cases z <;> decide +kernel

theorem ternary_cycle :
    fixed 3 [2,2,0]=[1,2,1] ∧ fixed 3 [1,2,1]=[2,2,0] := by decide +kernel


theorem fixed_of_peel {B : ℤ} (hb : 2 ≤ B) {w s : List ℤ} (v : valid B w)
    (p : w.Perm s) (ord : s.Pairwise (· ≤ ·)) {a b : ℤ} {t u : List ℤ} {z : ℕ}
    (hp : Peel s (a::t) z) (rev : (a::t).reverse=b::u) :
    fixed B w = output B a b t u z := by
  have same : sorted w=s := ((sorted_perm w).trans p).eq_of_pairwise' (sorted_order w) ord
  have sizes := p.length_eq.trans hp.length_eq
  have lr := congrArg List.length rev
  simp at lr
  simp only [List.length_cons] at sizes
  have width : w.length=(output B a b t u z).length := by
    simp only [output, List.length_append, List.length_cons, List.length_map, List.length_replicate]
    omega
  have validOut := output_digits hb (hp.within B (fun x hx => v x (p.mem_iff.mpr hx))) rev (n:=z)
  rw [fixed,same,ordinary_subtraction B hp rev,width,places_value B hb _ validOut]

/-- Binary subtraction fixes the unique nonzero leading-zero word at every width at least two. -/
theorem binary_cycle (z : ℕ) : fixed 2 (shortWord 2 z) = shortWord 2 z := by
  let w := shortWord 2 z
  let s := (0 : ℤ) :: (List.replicate z 1 ++ [1])
  have p : w.Perm s := by
    have h := List.perm_append_comm (l₁:=List.replicate (z+1) (1:ℤ)) (l₂:=[0])
    have rest : List.replicate (z+1) (1:ℤ) = List.replicate z 1 ++ [1] := by
      exact List.replicate_succ'
    simpa only [w,shortWord,show (2:ℤ)-1=1 by decide,rest,List.singleton_append,s] using h
  have ord : s.Pairwise (·≤·) := by
    change List.Pairwise (·≤·) ((0:ℤ)::(List.replicate z 1 ++ [1]))
    rw [← List.replicate_succ']
    simp
  have v : valid 2 w := by simp [valid,w,shortWord]
  have hp : Peel s [1] z := Peel.wrap 0 1 (by decide) (Peel.flat 1 z)
  exact (fixed_of_peel (by decide) v p ord hp (b:=1) (u:=[]) rfl).trans (output_one 2 z)

/-- A leading zero in a nonconstant output determines the entire word. -/
theorem leading_shape {B : ℤ} (hb : 2 ≤ B) (w : List ℤ) (v : valid B w)
    (different : trim (fixed B w) ≠ fixed B w) :
    fixed B w=List.replicate w.length 0 ∨ ∃ z, fixed B w=shortWord B z := by
  generalize eq : fixed B w = out at different ⊢
  have step := eq ▸ describe hb w v
  cases step with
  | flat j n p =>
    left
    have ln := p.length_eq
    simp only [List.length_replicate] at ln
    rw [ln]
  | sub s p ord a b t u z hp rev =>
    have va := positive_gaps hp a (by simp)
    rcases List.eq_nil_or_concat' t with rfl|⟨l,last,rfl⟩
    · have e : a=b ∧ []=u := by simpa using rev
      rw [← e.1,← e.2] at different ⊢
      by_cases a1 : a=1
      · subst a
        exact Or.inr ⟨z,output_one B z⟩
      · exact (different (trim_last _ (a-1) (by omega))).elim
    · have e : last=b ∧ l.reverse++[a]=u := by simpa using rev
      rw [← e.1,← e.2] at different
      exact (different (trim_several B a last l z (by omega))).elim

private theorem short_far {B : ℤ} (hb : 3 ≤ B) (z : ℕ) : ¬near (shortWord B z) := by
  rintro ⟨j,h⟩
  simp only [shortWord,List.replicate_succ,cost_append,cost_cons,cost_nil,add_zero] at h
  have p := cost_nonneg j (List.replicate z (B-1))
  have l := abs_bounds (0-j)
  have r := abs_bounds (B-1-j)
  omega

theorem iter_width (B : ℤ) (w : List ℤ) (k : ℕ) : ((fixed B)^[k] w).length=w.length := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply',fixed_length] using ih

theorem iter_valid {B : ℤ} (hb : 2 ≤ B) {w : List ℤ} (v : valid B w) (k : ℕ) :
    valid B ((fixed B)^[k] w) := by
  cases k with
  | zero => exact v
  | succ k => rw [Function.iterate_succ_apply']; exact fixed_valid hb _

theorem no_leading_cycle {B : ℤ} (hb : 3 ≤ B) (w : List ℤ) (v : valid B w)
    (len : 3 ≤ w.length) (ex : B ≠ 3 ∨ w.length ≠ 3) (nz : w≠List.replicate w.length 0)
    {n : ℕ} (pos : 0<n) (period : (fixed B)^[n] w=w) : trim w=w := by
  by_contra los
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [Function.iterate_succ_apply'] at period
  have hB : 2≤B := by omega
  have v' := iter_valid hB v k
  rcases leading_shape hB _ v' (by rwa [period]) with flat|⟨z,short⟩
  · rw [period,iter_width] at flat
    exact nz flat
  · rw [period] at short
    have far : ¬near w := short ▸ short_far hb z
    have farther (i : ℕ) : ¬near ((fixed B)^[i] w) := by
      induction i with
      | zero => exact far
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (far_step hB (iter_valid hB v i) ih (by simpa only [iter_width]) (by simpa only [iter_width])).1
    have stays := (far_step hB v' (farther k) (by simpa only [iter_width]) (by simpa only [iter_width])).2
    rw [period] at stays
    exact los stays

end KaprekarWidth
