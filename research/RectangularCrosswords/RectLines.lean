import WeakLines
import RectResidues

/-! Ordered starts of legal runs and the unique line with the maximum clue count. -/
namespace RectLines
open Finset RectResidues
open WeakLines (Line starts count mem_starts)

/-- Each white run starting inside the line contains at least k cells. -/
def Minimum (k n : ℕ) (w : Line) : Prop :=
  ∀ s ∈ starts n w, s+k ≤ n ∧ ∀ i, s ≤ i → i<s+k → w i=true

def loss (k t : ℕ) (w : Line) := t+1-count (span k t) w

theorem spaced {k n : ℕ} {w : Line} (full : Minimum k n w) {i j : ℕ}
    (hi : i ∈ starts n w) (hj : j ∈ starts n w) (lt : i<j) : i+(k+1) ≤ j := by
  obtain ⟨_,_,zero|black⟩ := mem_starts.mp hj
  · omega
  · by_contra! near
    have white := (full i hi).2 (j-1) (by omega) (by omega)
    simp [black] at white

theorem ordered {k n : ℕ} {w : Line} (full : Minimum k n w) :
    ∃ f : ℕ → ℕ, (∀ j < count n w, f j ∈ starts n w) ∧
      ∀ j d, j+d < count n w → f j+(k+1)*d ≤ f (j+d) := by
  let c := count n w
  let ord := (starts n w).orderEmbOfFin (k:=c) rfl
  let f (i : ℕ) := if h : i<c then ord ⟨i,h⟩ else 0
  have value (i : ℕ) (h : i<c) : f i=ord ⟨i,h⟩ := dif_pos h
  have mem (i : ℕ) (h : i<c) : f i ∈ starts n w := by
    rw [value i h]
    exact (starts n w).orderEmbOfFin_mem rfl _
  have gap (i : ℕ) (h : i+1<c) : f i+(k+1) ≤ f (i+1) := by
    apply spaced full (mem i (by omega)) (mem (i+1) h)
    rw [value i (by omega),value (i+1) h]
    exact ord.strictMono (show (⟨i,by omega⟩ : Fin c) < ⟨i+1,h⟩ from by simp)
  refine ⟨f,mem,?_⟩
  intro j d bound
  change j+d<c at bound
  induction d with
  | zero => simp
  | succ d ih =>
    have prev := ih (by omega)
    have next := gap (j+d) (by omega)
    rw [Nat.mul_succ]
    change _ ≤ f (j+d+1)
    omega

theorem count_bound {k t : ℕ} {w : Line} (full : Minimum k (span k t) w) :
    count (span k t) w ≤ t+1 := by
  by_contra! bad
  obtain ⟨f,mem,travel⟩ := ordered full
  have fit := (full _ (mem _ bad)).1
  have dist := travel 0 (t+1) (by omega)
  simp only [Nat.zero_add,Nat.mul_succ] at dist
  unfold span at fit
  omega

theorem maximal_color {k t i : ℕ} {w : Line} (hi : i<span k t)
    (full : Minimum k (span k t) w) (eq : count (span k t) w=t+1) :
    w i = decide (i%(k+1) ≠ k) := by
  obtain ⟨f,mem,travel⟩ := ordered full
  have loc (j : ℕ) (hj : j ≤ t) : f j=(k+1)*j := by
    have first := travel 0 j (by omega)
    have last := travel j (t-j) (by omega)
    rw [show j+(t-j)=t by omega] at last
    have fit := (full _ (mem t (by omega))).1
    have split : (k+1)*j+(k+1)*(t-j)=(k+1)*t := by rw [←Nat.mul_add]; congr 1; omega
    simp only [Nat.zero_add] at first
    unfold span at fit
    omega
  by_cases phase : i%(k+1)=k
  · have member := mem_separators.mpr ⟨hi,phase⟩
    rw [separator_image] at member
    obtain ⟨j,hj,rfl⟩ := mem_image.mp member
    have ht := mem_range.mp hj
    have bound := loc (j+1) (by omega)
    rw [Nat.mul_succ] at bound
    obtain ⟨_,_,zero|black⟩ := mem_starts.mp (mem (j+1) (by omega))
    · omega
    · rw [show f (j+1)-1=(k+1)*j+k by omega] at black
      simpa [phase] using black
  · let j := i/(k+1)
    have ht : j ≤ t := quotient_le hi
    have atJ := loc j ht
    have split : (k+1)*j+i%(k+1)=i := split_index k i
    have small : i%(k+1)<k+1 := Nat.mod_lt i (Nat.succ_pos k)
    simpa [phase] using (full _ (mem j (by omega))).2 i (by omega) (by omega)

theorem white_ends {k n i : ℕ} {w : Line} (hn : 0<n) (full : Minimum k n w)
    (left : w 0=true) (right : w (n-1)=true) (near : nearEnd k n i) : w i=true := by
  obtain ⟨hi,front|back⟩ := near
  · have start : 0 ∈ starts n w := mem_starts.mpr ⟨hn,left,Or.inl rfl⟩
    exact (full 0 start).2 i (by omega) (by omega)
  · cases wi : w i with
    | true => rfl
    | false =>
      have ilt : i<n-1 := by
        by_contra! no
        have e : i=n-1 := by omega
        simp [e,right] at wi
      let P (s : ℕ) := i<s ∧ s<n ∧ w s=true
      have ex : ∃ s, P s := ⟨n-1,ilt,by omega,right⟩
      let s := Nat.find ex
      have hs : P s := Nat.find_spec ex
      obtain ⟨after,inside,white⟩ := hs
      have black : w (s-1)=false := by
        cases z : w (s-1) with
        | false => rfl
        | true =>
          by_cases e : s-1=i
          · simp [e,wi] at z
          · exact False.elim ((Nat.find_min ex (show s-1<s by omega)) ⟨by omega,by omega,z⟩)
      have start : s ∈ starts n w := mem_starts.mpr ⟨inside,white,Or.inr black⟩
      have fits := (full s start).1
      omega

end RectLines
