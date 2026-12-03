import OMAReductions.R_oeis_a223734_R1
import Mathlib

/-!
# Computing primitive three-square representation counts in an interval

The triples have positive coordinates in nondecreasing order and greatest
common divisor one. For each fixed first pair, integer square roots bound
the possible third coordinates. The resulting array records each sum in
a finite interval, with a kernel proof connecting its entries to the
original set of representations in OEIS A223734.

The initial bounded-triple enumeration adapts @kingwarthur's accepted
finite certificate. The interval restriction and the proof of the
histogram are by @i-qedaudit. Source: https://oeis.org/A223734 .
-/

namespace ThreeSquareRanges

abbrev Triple := ℕ × ℕ × ℕ
def weight (t : Triple) := t.1^2+t.2.1^2+t.2.2^2
def valid (B : ℕ) (t : Triple) : Bool := decide (0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t≤B ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1)
def triples (B R : ℕ) : List Triple := ((List.range (R+1)) ×ˢ ((List.range (R+1)) ×ˢ (List.range (R+1)))).filter (valid B)
lemma triples_nodup (B R : ℕ) : (triples B R).Nodup :=
  (List.nodup_range.product (List.nodup_range.product List.nodup_range)).filter _
lemma mem_triples (B R : ℕ) (t : Triple) : t ∈ triples B R ↔
  t.1≤R ∧ t.2.1≤R ∧ t.2.2≤R ∧ 0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t≤B ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1 := by
  rcases t with ⟨x,y,z⟩
  simp [triples,valid,List.mem_product, and_assoc]
def weights (B R : ℕ) := (triples B R).map weight
def reps (n : ℕ) : Set Triple := {t | 0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2 ∧ weight t=n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1}
lemma reps_eq (B R n : ℕ) (hn : n≤B) (hB : B<(R+1)^2) :
    reps n = ↑(((triples B R).filter (fun t => weight t == n)).toFinset) := by
  ext t
  simp only [reps,Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset,List.mem_filter,beq_iff_eq,mem_triples]
  constructor
  · rintro ⟨hx,hxy,hyz,hw,hg⟩
    have hz : t.2.2≤R := by
      by_contra! h
      have hp := Nat.pow_le_pow_left (show R+1≤t.2.2 by omega) 2
      unfold weight at hw
      omega
    exact ⟨⟨by omega,by omega,hz,hx,hxy,hyz,by omega,hg⟩,hw⟩
  · rintro ⟨⟨_,_,_,hx,hxy,hyz,_,hg⟩,hw⟩
    exact ⟨hx,hxy,hyz,hw,hg⟩
lemma reps_count (B R n : ℕ) (hn : n≤B) (hB : B<(R+1)^2) :
    (reps n).encard = ((weights B R).count n : ℕ∞) := by
  rw [reps_eq B R n hn hB, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup ((triples_nodup B R).filter _)]
  simp [weights,List.count_eq_length_filter,List.filter_map,Function.comp_def]

def addWeights (a : Array ℕ) (xs : List ℕ) : Array ℕ :=
  xs.foldl (fun t i ↦ t.modify i Nat.succ) a

@[simp] theorem size_addWeights (a : Array ℕ) (xs : List ℕ) : (addWeights a xs).size=a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simpa [addWeights,List.foldl_cons] using ih (a.modify x Nat.succ)

theorem get_addWeights (xs : List ℕ) (a : Array ℕ) (i : ℕ) (hi : i<a.size) :
    (addWeights a xs)[i]'(by simpa using hi)=a[i]+xs.count i := by
  induction xs generalizing a with
  | nil => simp [addWeights]
  | cons x xs ih =>
    have him : i < (a.modify x Nat.succ).size := by simpa using hi
    change (addWeights (a.modify x Nat.succ) xs)[i]'(by simpa using him)=_
    rw [ih _ him,Array.getElem_modify]
    by_cases eq : x=i
    · subst x; simp [Nat.add_assoc,Nat.add_comm]
    · simp [eq]

def line (B x y : ℕ) (zs : List ℕ) : List ℕ :=
  if 0 < x ∧ x ≤ y ∧ x^2+2*y^2 ≤ B then
    let base := x^2+y^2
    let g := Nat.gcd x y
    zs.filterMap fun z ↦ if y ≤ z ∧ base+z^2 ≤ B ∧ Nat.gcd g z=1
      then some (base+z^2) else none
  else []

theorem line_eq (B x y : ℕ) (zs : List ℕ) :
    ((zs.map (fun z ↦ (x,y,z))).filter (valid B)).map weight = line B x y zs := by
  by_cases h : 0 < x ∧ x ≤ y ∧ x^2+2*y^2 ≤ B
  · induction zs with
    | nil => simp [line,h]
    | cons z zs ih =>
      have hy := h.2.1
      have hx := h.1
      by_cases accept : y ≤ z ∧ x^2+y^2+z^2≤B ∧ Nat.gcd (Nat.gcd x y) z=1
      · have gv : valid B (x,y,z)=true := by
          simp [valid,weight,hx,hy,accept.1,accept.2.1,←Nat.gcd_assoc,accept.2.2]
        simp only [List.map_cons,List.filter_cons_of_pos gv,List.map_cons,ih]
        simp [line,h,accept,weight]
      · have gv : valid B (x,y,z)=false := by
          simpa only [valid,weight,decide_eq_false_iff_not,←Nat.gcd_assoc,
            and_iff_right hx,and_iff_right hy] using accept
        have ng : ¬valid B (x,y,z)=true := by simp [gv]
        simp only [List.map_cons,List.filter_cons_of_neg ng,ih]
        simp [line,h,accept]
  · rw [line,if_neg h,List.map_eq_nil_iff,List.filter_eq_nil_iff]
    intro t ht hv
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    have good := of_decide_eq_true hv
    change 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x^2+y^2+z^2 ≤ B ∧ _ at good
    have yz := Nat.pow_le_pow_left good.2.2.1 2
    exact h ⟨good.1,good.2.1,by omega⟩

def fastWeights (B R : ℕ) : List ℕ :=
  (List.range (R+1)).flatMap fun x ↦
    (List.range (R+1)).flatMap fun y ↦ line B x y (List.range (R+1))

theorem fast_eq (B R : ℕ) : weights B R=fastWeights B R := by
  let zs := List.range (R+1)
  have ys (x : ℕ) (ys : List ℕ) :
      ((((ys ×ˢ zs).map fun yz ↦ (x,yz)).filter (valid B)).map weight) =
        ys.flatMap fun y ↦ line B x y zs := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.product_cons,List.map_append,List.filter_append,List.map_append,ih,List.flatMap_cons]
      congr 1
      simpa [List.map_map,Function.comp_def] using line_eq B x y zs
  have xs (xs : List ℕ) :
      (((xs ×ˢ (zs ×ˢ zs)).filter (valid B)).map weight) =
        xs.flatMap fun x ↦ zs.flatMap (fun y ↦ line B x y zs) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.product_cons,List.filter_append,List.map_append,ih,List.flatMap_cons,ys]
  exact xs _

theorem restrict_range {α : Type*} (f : ℕ → Option α) (R lo hi : ℕ) (hhi : hi ≤ R)
    (supported : ∀ z ≤ R, f z ≠ none → lo ≤ z ∧ z ≤ hi) :
    (List.range (R+1)).filterMap f =
      (List.range' (min lo (hi+1)) (hi+1-min lo (hi+1))).filterMap f := by
  let a := min lo (hi+1)
  have al : a ≤ lo := min_le_left _ _
  have ah : a ≤ hi+1 := min_le_right _ _
  have first : (List.range' 0 a).filterMap f=[] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro z hz
    have lz := (List.mem_range'_1.mp hz).2
    by_contra e
    have := (supported z (by omega) e).1
    omega
  have last : (List.range' (hi+1) (R-hi)).filterMap f=[] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro z hz
    obtain ⟨lb,ub⟩ := List.mem_range'_1.mp hz
    by_contra e
    have := (supported z (by omega) e).2
    omega
  have join : List.range' 0 a ++ List.range' a (hi+1-a) = List.range' 0 (hi+1) := by
    simpa only [Nat.zero_add,show a+(hi+1-a)=hi+1 by omega] using
      (List.range'_append_1 (s:=0) (m:=a) (n:=hi+1-a))
  have total : List.range' 0 (hi+1) ++ List.range' (hi+1) (R-hi) = List.range (R+1) := by
    simpa only [List.range_eq_range',Nat.zero_add,show hi+1+(R-hi)=R+1 by omega] using
      (List.range'_append_1 (s:=0) (m:=hi+1) (n:=R-hi))
  rw [←total,←join,List.filterMap_append,List.filterMap_append,first,last,List.nil_append,List.append_nil]

def shifted (L : ℕ) (ws : List ℕ) : List ℕ :=
  ws.filterMap fun t ↦ if L ≤ t then some (t-L) else none

theorem count_shifted (L n : ℕ) (hn : L ≤ n) (ws : List ℕ) :
    (shifted L ws).count (n-L)=ws.count n := by
  induction ws with
  | nil => rfl
  | cons t ws ih =>
    by_cases ht : L ≤ t
    · by_cases eq : t=n
      · subst t; simp [shifted,ht,shifted] at ih ⊢; omega
      · have ne : t-L ≠ n-L := by omega
        simp [shifted,ht,ne,eq] at ih ⊢; exact ih
    · have ne : t≠n := by omega
      simpa [shifted,ht,ne] using ih

def hit (L U x y z : ℕ) : Option ℕ :=
  let v := x^2+y^2+z^2
  if y ≤ z ∧ L ≤ v ∧ v ≤ U ∧ Nat.gcd (Nat.gcd x y) z=1 then some (v-L) else none

def windowLine (L U R x y : ℕ) : List ℕ :=
  if 0 < x ∧ x ≤ y ∧ x^2+2*y^2 ≤ U then
    let base := x^2+y^2
    let hi := min R (Nat.sqrt (U-base))
    let lo := min (max y (Nat.sqrt (L-base))) (hi+1)
    (List.range' lo (hi+1-lo)).filterMap (hit L U x y)
  else []

theorem shifted_line (L U R x y : ℕ) :
    shifted L (line U x y (List.range (R+1)))=windowLine L U R x y := by
  by_cases core : 0 < x ∧ x ≤ y ∧ x^2+2*y^2 ≤ U
  · rw [windowLine,if_pos core]
    have e (zs : List ℕ) : shifted L (line U x y zs) = zs.filterMap (hit L U x y) := by
      unfold line shifted
      rw [if_pos core,List.filterMap_filterMap]
      apply List.filterMap_congr
      intro z hz
      by_cases ok : y ≤ z ∧ x^2+y^2+z^2 ≤ U ∧ Nat.gcd (Nat.gcd x y) z=1
      · by_cases low : L ≤ x^2+y^2+z^2 <;> simp [hit,ok,low]
      · by_cases low : L ≤ x^2+y^2+z^2 <;> simp [hit,ok,low]
    rw [e]
    apply restrict_range _ R _ _ (min_le_left _ _)
    intro z hz h
    by_cases hitp : y ≤ z ∧ L ≤ x^2+y^2+z^2 ∧ x^2+y^2+z^2 ≤ U ∧ Nat.gcd (Nat.gcd x y) z=1
    · obtain ⟨hy,low,high,_⟩ := hitp
      have lower := Nat.sqrt_le_sqrt (show L-(x^2+y^2) ≤ z^2 by omega)
      rw [Nat.sqrt_eq'] at lower
      have upper : z ≤ Nat.sqrt (U-(x^2+y^2)) := Nat.le_sqrt.mpr (by rw [←sq]; omega)
      exact ⟨max_le hy lower,le_min hz upper⟩
    · simp [hit,hitp] at h
  · simp [line,windowLine,core,shifted]

def windowWeights (L U R : ℕ) : List ℕ :=
  (List.range (R+1)).flatMap fun x ↦ (List.range (R+1)).flatMap (windowLine L U R x)

theorem windowWeights_eq (L U R : ℕ) :
    shifted L (weights U R)=windowWeights L U R := by
  rw [fast_eq]
  simp only [shifted,fastWeights,windowWeights,List.filterMap_flatMap]
  refine List.flatMap_congr fun x _ ↦ List.flatMap_congr fun y _ ↦ ?_
  exact shifted_line L U R x y

open OMA.S_oeis_a223734

noncomputable def census (L U : ℕ) : ℕ := {n : ℕ | L≤n ∧ n≤U ∧ IsTerm n}.ncard

def windowArray (L U R : ℕ) : Array ℕ :=
  addWeights (Array.replicate (U+1-L) 0) (windowWeights L U R)

def windowMatches (L U R : ℕ) : List ℕ :=
  let a := windowArray L U R
  (List.range' L (U+1-L)).filter fun n ↦ a[n-L]?.getD 0 == 3

theorem window_at (L U R n : ℕ) (lo : L≤n) (hi : n≤U) :
    (windowArray L U R)[n-L]?.getD 0 = (weights U R).count n := by
  have bound : n-L < (Array.replicate (U+1-L) (0:ℕ)).size := by simp; omega
  have atn : n-L < (windowArray L U R).size := by simpa [windowArray] using bound
  rw [Array.getElem?_eq_getElem atn,Option.getD_some]
  have h := get_addWeights (windowWeights L U R) (Array.replicate (U+1-L) 0) (n-L) bound
  simpa [windowArray,←windowWeights_eq,count_shifted L n lo] using h

theorem census_eq (L U R : ℕ) (large : 0<L) (order : L≤U) (cap : U<(R+1)^2) :
    census L U=(windowMatches L U R).length := by
  have s : {n : ℕ | L≤n ∧ n≤U ∧ IsTerm n} = ↑(windowMatches L U R).toFinset := by
    ext n
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset,windowMatches,
      List.mem_filter,List.mem_range'_1,beq_iff_eq]
    by_cases inside : L≤n ∧ n≤U
    · obtain ⟨lo,hi⟩ := inside
      have hn : 0<n := by omega
      have h' : n<L+(U+1-L) := by omega
      have count := reps_count U R n hi cap
      change ((OMA.S_oeis_a223734.reps n).encard) = _ at count
      simp [lo,hi,h',IsTerm,hn,count,window_at L U R n lo hi]
      exact ENat.natCast_inj (a:=(weights U R).count n) (b:=3)
    · constructor
      · rintro ⟨a,b,_⟩; exact (inside ⟨a,b⟩).elim
      · rintro ⟨⟨a,b⟩,_⟩; exact (inside ⟨a,by omega⟩).elim
  unfold census
  rw [s,Set.ncard_coe_finset]
  unfold windowMatches
  exact List.toFinset_card_of_nodup ((List.nodup_range' 1).filter _)

theorem join_census (L M U : ℕ) (h₁ : L≤M+1) (h₂ : M≤U) :
    census L U=census L M+census (M+1) U := by
  let a := {n : ℕ | L≤n ∧ n≤M ∧ IsTerm n}
  let b := {n : ℕ | M+1≤n ∧ n≤U ∧ IsTerm n}
  have eq : {n : ℕ | L≤n ∧ n≤U ∧ IsTerm n}=a∪b := by
    ext n
    change (L≤n ∧ n≤U ∧ IsTerm n) ↔ (L≤n ∧ n≤M ∧ IsTerm n) ∨ (M+1≤n ∧ n≤U ∧ IsTerm n)
    by_cases t : IsTerm n
    · simp only [t,and_true]; omega
    · simp [t]
  have dis : Disjoint a b := Set.disjoint_left.mpr fun n ha hb ↦ by
    change L≤n ∧ n≤M ∧ IsTerm n at ha
    change M+1≤n ∧ n≤U ∧ IsTerm n at hb
    omega
  have fa : a.Finite := (Set.finite_le_nat M).subset fun _ h ↦ h.2.1
  have fb : b.Finite := (Set.finite_le_nat U).subset fun _ h ↦ h.2.1
  unfold census
  rw [eq]
  exact Set.ncard_union_eq dis fa fb

/-- Check a small interval using its computed count. -/
theorem certify (L U R v : ℕ) (hl : 0 < L) (ho : L ≤ U) (hr : U < (R+1)^2)
    (checked : (windowMatches L U R).length=v) : census L U=v :=
  (census_eq L U R hl ho hr).trans checked

theorem combine (L M U a b : ℕ) (hl : L ≤ M+1) (hu : M ≤ U)
    (left : census L M=a) (right : census (M+1) U=b) : census L U=a+b :=
  (join_census L M U hl hu).trans (congrArg₂ Nat.add left right)

theorem empty_interval (L U : ℕ) (zero : census L U=0) :
    ∀ n : ℕ, L≤n → n≤U → ¬IsTerm n := by
  have finite : {n : ℕ | L≤n ∧ n≤U ∧ IsTerm n}.Finite :=
    (Set.finite_le_nat U).subset fun _ h ↦ h.2.1
  have empty := (Set.ncard_eq_zero finite).mp zero
  intro n lo hi term
  have mem : n ∈ {n : ℕ | L≤n ∧ n≤U ∧ IsTerm n} := ⟨lo,hi,term⟩
  rw [empty] at mem
  exact mem

end ThreeSquareRanges
