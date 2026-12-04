import LunarWords

/-! Reading a divisor support one positive gap at a time. -/
namespace LunarScan
open LunarWords LunarRules LunarGaps LunarSupports Finset

theorem adj_first {g : ℕ} (p : 0<g) (v : List ℕ) : Adjacent (anchors (g::v)) 0 g :=
  ⟨zero_mem _,first_mem _ _,p,fun _ h t => first_le t h⟩

theorem adj_shift {g i j : ℕ} (p : 0<g) (v : List ℕ) :
    Adjacent (anchors (g::v)) (g+i) (g+j) ↔ Adjacent (anchors v) i j := by
  simp only [Adjacent,shifted p,Nat.add_lt_add_iff_left]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h k hk lt
    have le := h (g+k) ((shifted p v k).mpr hk) (by omega)
    omega
  · intro h k hk gt
    rcases member.mp hk with rfl|⟨k,inner,rfl⟩
    · omega
    · have le := h k inner (by omega)
      omega

theorem adjacent_cons {g i j : ℕ} (p : 0<g) (v : List ℕ) (a : Adjacent (anchors (g::v)) i j) :
    (i=0 ∧ j=g) ∨ ∃ x y, i=g+x ∧ j=g+y ∧ Adjacent (anchors v) x y := by
  obtain ⟨im,jm,lt,bounds⟩ := a
  rcases member.mp im with rfl|⟨x,hx,rfl⟩
  · have le := bounds g (first_mem g v) p
    have ge := first_le lt jm
    exact Or.inl ⟨rfl,by omega⟩
  · rcases member.mp jm with rfl|⟨y,hy,rfl⟩
    · omega
    · exact Or.inr ⟨x,y,rfl,rfl,(adj_shift p v).mp ⟨(shifted p v x).mpr hx,(shifted p v y).mpr hy,lt,bounds⟩⟩

def edge (e m g : ℕ) (v : List ℕ) := g ≤ m+1 ∧
    (m<g+2 → 2∈anchors v ∨ (e=1 ∧ 1∈anchors v)) ∧
    (e=0 → m<g+1 → 1∈anchors v)

def accepts (e m : ℕ) : List ℕ → Prop
  | [] => True
  | g::v => edge e m g v ∧ accepts e m v

theorem rule_start {g : ℕ} (p : 0<g) (v : List ℕ) (e m : ℕ) :
    rule (anchors (g::v)) e m 0 g ↔ edge e m g v := by simp only [rule,edge,Nat.zero_add,shifted p]

theorem rule_shift {g : ℕ} (p : 0<g) (v : List ℕ) (e m i j : ℕ) :
    rule (anchors (g::v)) e m (g+i) (g+j) ↔ rule (anchors v) e m i j := by
  simp only [rule,Nat.add_assoc,shifted p,Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left]

theorem all_edges (e m : ℕ) {v : List ℕ} (pv : Positive v) :
    (∀ i j, Adjacent (anchors v) i j → rule (anchors v) e m i j) ↔ accepts e m v := by
  induction v with
  | nil => simp [anchors,Adjacent,accepts]
  | cons g v ih =>
    obtain ⟨pg,pt⟩ := pos_cons.mp pv
    constructor
    · intro h
      exact ⟨(rule_start pg _ _ _).mp (h _ _ (adj_first pg v)),
        (ih pt).mp (fun i j a => (rule_shift pg _ _ _ _ _).mp (h _ _ ((adj_shift pg _).mpr a)))⟩
    · rintro ⟨head,tail⟩ i j a
      rcases adjacent_cons pg v a with ⟨rfl,rfl⟩|⟨x,y,rfl,rfl,xy⟩
      · exact (rule_start pg _ _ _).mpr head
      · exact (rule_shift pg _ _ _ _ _).mpr ((ih pt).mpr tail _ _ xy)

theorem support_test {v : List ℕ} (pv : Positive v) {m : ℕ} (hm : 3 ≤ m) :
    divides (anchors v) (target (v.sum+m) 2) ↔ 2∉anchors v ∧ accepts (headSize (anchors v)) m v := by
  rw [characterization hm (last_mem _) (bounded _),all_edges _ _ pv]
  simp only [zero_mem,true_and]

end LunarScan
