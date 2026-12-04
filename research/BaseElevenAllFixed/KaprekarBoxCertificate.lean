import NestedKaprekarGeometry
import KaprekarFixedSupport

/-! Checked interval-support certificates for arbitrary digit multiplicities. -/
namespace KaprekarBoxCertificate
open NestedKaprekarBands NestedKaprekarGeometry KaprekarFixedBalance KaprekarFixedObstruction

abbrev Shape := List Edge × Option ℤ
abbrev Weights := List (List ℤ)

structure Key where
  outer : Edge
  inner : Edge
  center : Option ℤ
deriving DecidableEq

def rhs (B : ℤ) (k : Key) (f : ℤ → ℤ) : ℤ :=
  f (gap k.inner-1)-f (gap k.inner)+f (B+1-gap k.outer)-f (B-gap k.outer)

def weight (rows : Weights) (index : ℕ) (d : ℤ) : ℤ :=
  ((rows[index]?.getD [])[d.toNat]?).getD 0

inductive Trace where
  | close (w : ℕ)
  | thin (w : ℕ) (next : Trace)
  | fork (e : Edge) (without withEdge : Trace)
  | hit (row : ℕ)

def safe (B : ℤ) (k : Key) (f : ℤ → ℤ) (possible : List Edge) : Bool :=
  possible.all (fun e => decide (0 ≤ loss B f e)) && decide (0 ≤ middleLoss B f k.center)
def leastScore (B : ℤ) (k : Key) (f : ℤ → ℤ) (required : Finset Edge) : ℤ :=
  required.sum (loss B f) + middleLoss B f k.center

def prune (B : ℤ) (f : ℤ → ℤ) (required : Finset Edge) (possible : List Edge) :=
  possible.filter fun e => decide (e ∈ required ∨ loss B f e ≤ 0)

def check (B : ℤ) (weights : Weights) (catalog : List Shape) (k : Key) :
    Trace → Finset Edge → List Edge → Bool
  | .close w, req, allow =>
    let f := weight weights w
    safe B k f allow && decide (rhs B k f < leastScore B k f req)
  | .thin w t, req, allow =>
    let f := weight weights w
    safe B k f allow && decide (leastScore B k f req=rhs B k f) &&
      check B weights catalog k t req (prune B f req allow)
  | .fork e no yes, req, allow =>
    check B weights catalog k no req (allow.filter (· != e)) &&
    check B weights catalog k yes (insert e req) (allow.filter (fun j => decide (comparable e j)))
  | .hit j, req, allow =>
    match catalog[j]? with
    | none => false
    | some row =>
      decide (allow.toFinset=req ∧ req=row.1.toFinset ∧ k.center=row.2)

/-- Consequences of the ordinary fixed-point equation used to check a box. -/
structure Feasible (B : ℤ) (k : Key) (es : List Edge) : Prop where
  order : es.Pairwise strict
  lower : ∀ (f : ℤ → ℤ) (required : Finset Edge), (∀ e ∈ required, e ∈ es) →
    (∀ e ∈ es, 0 ≤ loss B f e) → 0 ≤ middleLoss B f k.center →
    leastScore B k f required ≤ rhs B k f

private theorem is_safe {B : ℤ} {k : Key} {f : ℤ → ℤ} {es allow : List Edge}
    (pred : safe B k f allow=true) (within : ∀ e ∈ es, e ∈ allow) :
    (∀ e ∈ es, 0 ≤ loss B f e) ∧ 0 ≤ middleLoss B f k.center := by
  simp only [safe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pred
  exact ⟨fun e he => pred.1 e (within e he),pred.2⟩

theorem sound {B : ℤ} {weights : Weights} {catalog : List Shape} {k : Key} {es : List Edge}
    (orderedCatalog : ∀ row ∈ catalog, row.1.Pairwise strict) (valid : Feasible B k es)
    (t : Trace) {req : Finset Edge} {allow : List Edge}
    (needed : ∀ e ∈ req, e ∈ es) (allowed : ∀ e ∈ es, e ∈ allow)
    (checked : check B weights catalog k t req allow=true) : (es,k.center) ∈ catalog := by
  induction t generalizing req allow with
  | close w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨pos,mid⟩ := is_safe checked.1 allowed
    exact (not_lt_of_ge (valid.lower _ req needed pos mid) checked.2).elim
  | thin w t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨safe',tight⟩,next⟩ := checked
    obtain ⟨pos,mid⟩ := is_safe safe' allowed
    apply ih needed _ next
    intro e he
    apply List.mem_filter.mpr
    refine ⟨allowed e he,decide_eq_true ?_⟩
    by_cases used : e ∈ req
    · exact Or.inl used
    · right
      have more : ∀ j ∈ insert e req, j ∈ es := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact he
        · exact needed j hj
      have bound := valid.lower (weight weights w) (insert e req) more pos mid
      simp only [leastScore,Finset.sum_insert used] at bound tight
      change loss B (weight weights w) e + req.sum (loss B (weight weights w)) + _ ≤ _ at bound
      omega
  | fork e no yes ino iyes =>
    simp only [check,Bool.and_eq_true] at checked
    obtain ⟨n,y⟩ := checked
    by_cases used : e ∈ es
    · apply iyes _ _ y
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact used
        · exact needed a ha
      · intro a ha
        exact List.mem_filter.mpr ⟨allowed a ha,decide_eq_true (pairs_comparable valid.order used ha)⟩
    · apply ino needed _ n
      intro a ha
      have ne : a≠e := fun same => used (same ▸ ha)
      exact List.mem_filter.mpr ⟨allowed a ha,by simpa using ne⟩
  | hit j =>
    simp only [check] at checked
    split at checked
    next => contradiction
    next row index =>
      obtain ⟨upper,lower,center⟩ := of_decide_eq_true checked
      have mem := List.mem_of_getElem? index
      have support : es.toFinset=req := by
        apply Finset.Subset.antisymm
        · intro e he
          rw [← upper]
          exact List.mem_toFinset.mpr (allowed e (List.mem_toFinset.mp he))
        · intro e he
          exact List.mem_toFinset.mpr (needed e he)
      have same := from_support valid.order (orderedCatalog row mem) (support.trans lower)
      simpa only [same,center,Prod.mk.eta] using mem

end KaprekarBoxCertificate
