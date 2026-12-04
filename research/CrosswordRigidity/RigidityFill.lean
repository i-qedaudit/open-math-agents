import RigidityDesign
import RigidityBands

/-! Matching the extreme bands forces all intervening cells of a line, in both coordinate directions. -/
namespace RigidityFill
open BlackBands RigidityDesign RigidityProjection RigidityBands RectLines
open WeakLines (Line count)
open WeakGrid (Board)

def middle (d : ℕ) := 4+(3+d)%4
def front (d : ℕ) := if d=0 then 3 else middle d
def back (d : ℕ) := if d=3 then 8 else middle d

theorem front_tag {s d : ℕ} (hs : 2 ≤ s) (hd : d<4) : tag (dim s) (index 0 d)=front d := by
  unfold tag dim index front middle
  split_ifs <;> omega
theorem back_tag {s d : ℕ} (hs : 2 ≤ s) (hd : d<4) : tag (dim s) (index (s-1) d)=back d := by
  unfold tag dim index back middle
  split_ifs <;> omega
theorem middle_tag {s t d : ℕ} (lo : 0<t) (up : t<s-1) (hd : d<4) : tag (dim s) (index t d)=middle d := by
  unfold tag dim index middle
  split_ifs <;> omega

theorem embed_tag {s j : ℕ} (hs : 1 ≤ s) (hj : j<dim (kept s)) :
    tag (dim s) (embed s j)=tag (dim (kept s)) j := by
  unfold embed tag dim kept at *
  split_ifs <;> omega

def Anchored (s : ℕ) (v : Line) := ∃ d<4, v (index 0 d)=false ∧ v (index (s-1) d)=false ∧
  ∀ t, 0<t → t<s-1 → ∀ e<4, v (index t e)=decide (e ≠ d)

def anchorTable (f : ℕ → Bool) := ∃ d : Fin 4, f (front d)=false ∧ f (back d)=false ∧
    ∀ e : Fin 4, f (middle e)=decide (e ≠ d)
instance (f : ℕ → Bool) : Decidable (anchorTable f) := by unfold anchorTable; infer_instance

set_option maxRecDepth 10000 in
theorem horizontal_table : ∀ k : Fin 32, ∀ x : Fin 12, anchorTable (color k x) := by decide +kernel
set_option maxRecDepth 10000 in
theorem vertical_table : ∀ k : Fin 32, ∀ x : Fin 12, anchorTable (fun i => color k i x) := by decide +kernel

theorem anchor_of_table {s : ℕ} (hs : 2 ≤ s) {f : ℕ → Bool} (table : anchorTable f) :
    Anchored s (fun j => f (tag (dim s) j)) := by
  obtain ⟨d,darkL,darkR,core⟩ := table
  refine ⟨d,d.isLt,by change f _=false; rwa [front_tag hs d.isLt],by change f _=false; rwa [back_tag hs d.isLt],?_⟩
  intro t ht high e he
  change f _=decide (e ≠ (d:ℕ))
  rw [middle_tag ht high he]
  simpa only [ne_eq,Fin.ext_iff] using core ⟨e,he⟩

theorem line_eq {s : ℕ} {w v : Line} (hs : 1 ≤ s) (legal : Minimum 3 (dim s) w)
    (full : count (dim s) w=s+1) (anchor : 2 ≤ s → Anchored s v)
    (boundary : ∀ j<dim (kept s), w (embed s j)=v (embed s j)) :
    ∀ j<dim s, w j=v j := by
  intro j hj
  by_cases one : s=1
  · subst s
    simpa only [embed_one] using boundary j hj
  have big : 2 ≤ s := by omega
  have len : dim (kept s)=14 := by unfold dim kept; omega
  have left {i : ℕ} (hi : i<7) : w i=v i := by
    have eq := boundary i (by omega)
    simpa [embed,hi] using eq
  have right {i : ℕ} (hi : i<dim s) (far : dim s ≤ i+7) : w i=v i := by
    have large : 7 ≤ i-4*(s-2) := by unfold dim at *; omega
    have small : i-4*(s-2)<dim (kept s) := by rw [len]; unfold dim at hi; omega
    have e : embed s (i-4*(s-2))=i := by unfold embed; split <;> omega
    simpa [e] using boundary _ small
  by_cases near : j<7
  · exact left near
  by_cases far : dim s ≤ j+7
  · exact right hj far
  obtain ⟨d,hd,lv,rv,core⟩ := anchor big
  have dark₁ : w (index 0 d)=false := (left (by unfold index; omega)).trans lv
  have dark₂ : w (index (s-1) d)=false := (right (by unfold index dim; omega)
    (by unfold index dim; omega)).trans rv
  have pos : 0<(j-3)/4 := by omega
  have up : (j-3)/4<s-1 := by unfold dim at far; omega
  have mod4 : (j-3)%4<4 := Nat.mod_lt _ (by decide)
  have eq : index ((j-3)/4) ((j-3)%4)=j := by unfold index; omega
  have actual := fixed_between legal full pos up (by omega) hd dark₁ dark₂ _ mod4
  have expected := core _ pos up _ mod4
  rw [eq] at actual expected
  exact actual.trans expected.symm

end RigidityFill
