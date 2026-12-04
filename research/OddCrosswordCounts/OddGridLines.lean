import Mathlib

/-! One-dimensional white runs of length at least m inside [-m,m]. -/
namespace OddGridLines

abbrev Line := ℤ → Prop

def bounded (m : ℕ) (w : Line) : Prop := ∀ x, w x → -(m:ℤ) ≤ x ∧ x ≤ m

/-- Each white cell lies inside a white interval of length m. -/
def longRuns (m : ℕ) (w : Line) : Prop :=
  ∀ x, w x → ∃ a : ℤ, a ≤ x ∧ x < a+m ∧ ∀ y, a ≤ y → y < a+m → w y

def segment (l r : ℕ) (h : Bool) (x : ℤ) : Prop :=
  (x < 0 ∧ -x ≤ l) ∨ (x = 0 ∧ h = true) ∨ (0 < x ∧ x ≤ r)

/-- Every witness interval starts at or before 1 and ends at or beyond -1. -/
theorem window_bounds {m : ℕ} {w : Line} (hm : 0 < m) (inside : bounded m w)
    {a : ℤ} (allWhite : ∀ y, a ≤ y → y < a+m → w y) :
    a ≤ 1 ∧ -1 < a+(m:ℤ) := by
  have first := inside a (allWhite a (by omega) (by omega))
  have last := inside (a+m-1) (allWhite _ (by omega) (by omega))
  omega

theorem towards_center {m : ℕ} {w : Line} (hm : 0 < m) (inside : bounded m w)
    (long : longRuns m w) {x y : ℤ} (hx : w x)
    (between : 0 < y ∧ y ≤ x ∨ x ≤ y ∧ y < 0) : w y := by
  obtain ⟨a,lo,hi,allWhite⟩ := long x hx
  have edge := window_bounds hm inside allWhite
  apply allWhite <;> omega

theorem black_half {m : ℕ} {w : Line} (hm : 0 < m) (inside : bounded m w)
    (long : longRuns m w) (black : ¬ w 0) {x y : ℤ} (hx : w x)
    (same : (0 < x ∧ 0 < y ∧ y ≤ m) ∨ (x < 0 ∧ -(m:ℤ) ≤ y ∧ y < 0)) : w y := by
  obtain ⟨a,lo,hi,allWhite⟩ := long x hx
  have edge := window_bounds hm inside allWhite
  have skip : 0 < a ∨ a+(m:ℤ) ≤ 0 := by
    by_contra! h
    exact black (allWhite 0 h.1 h.2)
  apply allWhite <;> omega

noncomputable def peak (m : ℕ) (p : ℕ → Prop) : ℕ := by
  classical
  exact Nat.findGreatest p m

theorem peak_le (m : ℕ) (p : ℕ → Prop) : peak m p ≤ m := by
  classical
  exact Nat.findGreatest_le _

theorem peak_spec {m : ℕ} {p : ℕ → Prop}
    (down : ∀ i j, 0 < i → i ≤ j → p j → p i) {i : ℕ} (pos : 0 < i) :
    (i ≤ m ∧ p i) ↔ i ≤ peak m p := by
  classical
  constructor
  · rintro ⟨im,yes⟩
    exact Nat.le_findGreatest im yes
  · intro le
    have posTop : 0 < peak m p := by omega
    have yes : p (peak m p) := Nat.findGreatest_of_ne_zero rfl (by omega)
    exact ⟨le.trans (peak_le m p), down _ _ pos le yes⟩

theorem endpoints {m : ℕ} {w : Line} (hm : 0 < m) (inside : bounded m w)
    (long : longRuns m w) (h : Bool) (center : h = true ↔ w 0) :
    w = segment (peak m (fun i => w (-(i:ℤ)))) (peak m (fun i => w i)) h := by
  funext x
  apply propext
  have posDown : ∀ i j : ℕ, 0 < i → i ≤ j → w j → w i := by
    intro i j hi ij hj
    exact towards_center hm inside long hj (Or.inl ⟨by omega,by omega⟩)
  have negDown : ∀ i j : ℕ, 0 < i → i ≤ j → w (-(j:ℤ)) → w (-(i:ℤ)) := by
    intro i j hi ij hj
    exact towards_center hm inside long hj (Or.inr ⟨by omega,by omega⟩)
  by_cases pos : 0 < x
  · have e := peak_spec (m:=m) posDown (i:=x.toNat) (by omega)
    have cast : (x.toNat:ℤ) = x := by omega
    rw [cast] at e
    simp only [segment,not_lt_of_ge (by omega : 0 ≤ x),false_and,
      ne_of_gt pos,false_or,pos,true_and]
    constructor
    · intro hx
      have bounds := inside x hx
      have val := e.mp ⟨by omega,hx⟩
      omega
    · intro bound
      exact (e.mpr (by omega)).2
  · by_cases neg : x < 0
    · have e := peak_spec (m:=m) negDown (i:=(-x).toNat) (by omega)
      have cast : -(((-x).toNat:ℤ)) = x := by omega
      rw [cast] at e
      simp only [segment,neg,true_and,ne_of_lt neg,false_and, pos,or_false]
      constructor
      · intro hx
        have bounds := inside x hx
        have val := e.mp ⟨by omega,hx⟩
        omega
      · intro bound
        exact (e.mpr (by omega)).2
    · have z : x = 0 := by omega
      subst x
      simpa [segment] using center.symm

theorem section_bounded {m l r : ℕ} (hl : l ≤ m) (hr : r ≤ m) (h : Bool) :
    bounded m (segment l r h) := by
  intro x hx
  rcases hx with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega

theorem white_center_iff {m l r : ℕ} (hm : 0 < m) :
    longRuns m (segment l r true) ↔ m ≤ l+1+r := by
  have interval (x : ℤ) : segment l r true x ↔ -(l:ℤ) ≤ x ∧ x ≤ r := by
    simp only [segment, and_true]
    omega
  constructor
  · intro long
    obtain ⟨a,_,_,allWhite⟩ := long 0 ((interval 0).mpr (by omega))
    have first := (interval a).mp (allWhite a (by omega) (by omega))
    have last := (interval (a+m-1)).mp (allWhite _ (by omega) (by omega))
    omega
  · intro span x hx
    have bounds := (interval x).mp hx
    refine ⟨min x ((r:ℤ)-m+1),by omega,by omega,?_⟩
    intro y lo hi
    apply (interval y).mpr
    omega

theorem black_center_iff {m l r : ℕ} (hm : 0 < m) (hl : l ≤ m) (hr : r ≤ m) :
    longRuns m (segment l r false) ↔ (l=0 ∨ l=m) ∧ (r=0 ∨ r=m) := by
  have inside := section_bounded hl hr false
  have black : ¬segment l r false 0 := by simp [segment]
  constructor
  · intro long
    constructor
    · by_cases z : l=0
      · exact Or.inl z
      · have h1 : segment l r false (-1) := by simp [segment]; omega
        have full := black_half hm inside long black h1 (y:=-(m:ℤ)) (Or.inr (by omega))
        simp only [segment] at full
        right; omega
    · by_cases z : r=0
      · exact Or.inl z
      · have h1 : segment l r false 1 := by simp [segment]; omega
        have full := black_half hm inside long black h1 (y:=(m:ℤ)) (Or.inl (by omega))
        simp only [segment] at full
        right; omega
  · rintro ⟨left,right⟩ x hx
    rcases hx with neg | mid | pos
    · refine ⟨-(m:ℤ),by omega,by omega,fun y lo hi => Or.inl (by omega)⟩
    · simp at mid
    · refine ⟨1,by omega,by omega,fun y lo hi => Or.inr (Or.inr (by omega))⟩

end OddGridLines
