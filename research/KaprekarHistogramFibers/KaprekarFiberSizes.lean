import KaprekarFiberHistogram
import MultisetMapFibers

/-! Count the distinct output words in each attainable histogram class. -/
namespace KaprekarFiberSizes
open KaprekarImageGaps KaprekarImageCodes KaprekarRawGaps KaprekarFiberWords KaprekarFiberHistogram
open MultisetMapFibers

def singles (b j : ℕ) : Finset ℕ := ({j+1,b-j} : Finset ℕ).filter fun u => 1≤u ∧ u<b
def ends (b a d : ℕ) : Finset (ℕ × ℕ) :=
  (({a,b-a} : Finset ℕ) ×ˢ ({d,b-d} : Finset ℕ)).filter fun t => t.2≤t.1

def liftCount (b u v : ℕ) (p : Multiset ℕ) :=
  ∏ j ∈ Finset.range (rank b),
    (((Finset.Icc v u).filter (fun t => fold b t=j)).card+p.count j-1).choose (p.count j)

def weight (b : ℕ) : Code → ℕ
  | .flat => 1
  | .one j => (singles b j).card
  | .many a d p => ∑ t ∈ ends b a d, liftCount b t.1 t.2 p

private theorem mem_singles {b u j : ℕ} (jr : j<rank b) :
    u∈singles b j ↔ 1≤u ∧ u<b ∧ fold b (u-1)=j := by
  simp only [singles,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  unfold fold top rank at *; omega

theorem mem_ends {b a d u v : ℕ} (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) (dh : d≤half b) :
    (u,v)∈ends b a d ↔ 1≤v ∧ v≤u ∧ u<b ∧ label b u=a ∧ label b v=d := by
  simp only [ends,Finset.mem_filter,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton]
  unfold label half at *; omega

private abbrev Family := Σ _ : ℕ × ℕ, Multiset ℕ
private def manyEmbedding : Family ↪ Code where
  toFun := fun ⟨(u,v),q⟩ => .many u v q
  inj' := by rintro ⟨⟨u,v⟩,p⟩ ⟨⟨x,y⟩,q⟩ e; cases e; rfl
private def oneEmbedding : ℕ ↪ Code := ⟨Code.one,fun _ _ e => Code.one.inj e⟩
private def preimages (b : ℕ) : Code → Finset Code
  | .flat => {.flat}
  | .one j => (singles b j).map oneEmbedding
  | .many a d p =>
    ((ends b a d).sigma (fun t => table (Finset.Icc t.2 t.1) (fold b) p (rank b))).map manyEmbedding

private theorem mem_preimages {b w : ℕ} {c : Code} (h : admissible b w c) (r : Code) :
    r∈preimages b c ↔ r∈codeFiber b w c := by
  change _ ↔ rawOk b w r ∧ classify b r=c
  cases c with
  | flat => cases r <;> simp [preimages,rawOk,classify]
  | one j =>
    rw [preimages,Finset.mem_map]
    cases r with
    | flat | many => simp [oneEmbedding,classify]
    | one u =>
      change (∃ a∈singles b j, Code.one a=Code.one u) ↔ (1≤u ∧ u<b ∧ 2≤w) ∧ Code.one (fold b (u-1))=Code.one j
      simp only [Code.one.injEq,exists_eq_right]
      rw [mem_singles h.2]
      have hw := h.1
      tauto
  | many a d p =>
    obtain ⟨pa,ah,pd,dh,range,cap⟩ := h
    have all : p.filter (·<rank b)=p := Multiset.filter_eq_self.mpr (fun j hj => (range j hj).2)
    rw [preimages,Finset.mem_map]
    constructor
    · rintro ⟨⟨⟨u,v⟩,q⟩,belongs,rfl⟩
      obtain ⟨he,ht⟩ := Finset.mem_sigma.mp belongs
      obtain ⟨pv,vu,ub,au,dv⟩ := (mem_ends pa ah pd dh).mp he
      obtain ⟨rq,eq⟩ := (mem_table _ _ _ _ _).mp ht
      rw [all] at eq
      have sizes := congrArg Multiset.card eq
      simp only [Multiset.card_map] at sizes
      exact ⟨⟨pv,vu,ub,fun j hj => Finset.mem_Icc.mp (rq j hj),sizes ▸ cap⟩,by change Code.many (label b u) (label b v) (q.map (fold b))=.many a d p; rw [au,dv,eq]⟩
    · rintro ⟨valid,eq⟩
      cases r with
      | flat | one => cases eq
      | many u v q =>
        obtain ⟨pv,vu,ub,rng,_⟩ := valid
        obtain ⟨au,dv,qp⟩ := Code.many.inj eq
        exact ⟨⟨(u,v),q⟩,Finset.mem_sigma.mpr ⟨(mem_ends pa ah pd dh).mpr ⟨pv,vu,ub,au,dv⟩,
          (mem_table _ _ _ _ _).mpr ⟨fun j hj => Finset.mem_Icc.mpr (rng j hj),qp.trans all.symm⟩⟩,rfl⟩

theorem count_fiber {b w : ℕ} (hb : 2≤b) (pad : Bool) {c : Code} (h : admissible b w c) :
    (fiber b pad w (value b pad w c)).ncard=weight b c := by
  rw [← (fiber_bijection hb pad h).ncard_eq]
  have eq : codeFiber b w c=(preimages b c : Set Code) := Set.ext (fun r => (mem_preimages h r).symm)
  rw [eq,Set.ncard_coe_finset]
  cases c <;> simp [preimages,weight,Finset.card_sigma,card_table,liftCount]

theorem same_fibers {b w : ℕ} (hb : 2≤b) {c : Code} (h : admissible b w c) :
    (fiber b false w (value b false w c)).ncard=(fiber b true w (value b true w c)).ncard := by
  rw [count_fiber hb false h,count_fiber hb true h]

end KaprekarFiberSizes
