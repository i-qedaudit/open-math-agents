import OddFrameGeometry
import OddFrameRecovery
import CrosswordRigidity

/-! Two strip names determine every six-row optimum throughout the odd-width family. -/
namespace OddFrameModels
open OddFrameBoard OddFrameProfile OddFrameDrawing OddFrameGeometry OddBandChains OddFrameData
open OddFrameExtraction OddStripTests SixStripBits CrosswordRigidity

def grid (s : ℕ) (p : ℕ × ℕ) := picture 6 (width s) (draw s p.1 (wordAt s p.2))

theorem label_mem {s f x : ℕ} : (f,x) ∈ labels s ↔ f ∈ frames ∧ x ∈ seed s f := by simp [labels]

theorem member_zero (f x : ℕ) : x ∈ seed 0 f ↔ thin f=true ∧ x=0 := by
  by_cases h : thin f=true <;> simp [seed,h]
theorem member_one (f x : ℕ) : x ∈ seed 1 f ↔ x ∈ centers ∧ starts f x=true := by simp [seed]
theorem member_long {s : ℕ} (hs : 2 ≤ s) (f x : ℕ) :
    x ∈ seed s f ↔ x ∈ live ∧ starts f x=true := by simp [seed,show s ≠ 0 by omega,show s ≠ 1 by omega]
theorem center_mem {x : ℕ} : x ∈ centers ↔ x ∈ bands ∧ mirror x=x := by
  rw [←centers_exact,List.mem_filter,beq_iff_eq]

theorem model_valid {s f x : ℕ} (hp : (f,x) ∈ labels s) : Valid s f (wordAt s x) := by
  obtain ⟨hf,hx⟩ := label_mem.1 hp
  match s with
  | 0 => exact ⟨hf,⟨by simp,by simp,by simp⟩,by simp,fun _ => ((member_zero ..).1 hx).1⟩
  | 1 =>
    obtain ⟨center,first⟩ := (member_one ..).1 hx
    obtain ⟨band,turn⟩ := center_mem.1 center
    refine ⟨hf,⟨?_,?_,by simp⟩,?_,by omega⟩
    · intro t ht
      obtain rfl : t=0 := by omega
      simpa [wordAt] using band
    · intro t ht
      obtain rfl : t=0 := by omega
      simpa [wordAt] using turn.symm
    · simpa [wordAt] using first
  | n+2 =>
    obtain ⟨reg,first⟩ := (member_long (by omega) ..).1 hx
    exact ⟨hf,model (by omega) reg,fun _ => by simpa [wordAt] using first,by omega⟩

theorem winner {s : ℕ} {p : ℕ×ℕ} (hp : p ∈ labels s) : grid s p ∈ winners 6 (width s) :=
  ⟨_,characterization.1 (qualifies (model_valid hp)),rfl⟩

theorem choose_label {s : ℕ} {g : WeakGrid.Board} (h : Local s g) :
    ∃ x, (frame h,x) ∈ labels s ∧ ∀ t<s, wordAt s x t=block h t := by
  have v := OddFrameRecovery.consistent h
  match s with
  | 0 => exact ⟨0,label_mem.2 ⟨v.frame,(member_zero ..).2 ⟨v.thin rfl,rfl⟩⟩,by simp⟩
  | 1 =>
    have turn := v.path.reflection 0 (by decide)
    have mid := center_mem.2 ⟨v.path.alphabet 0 (by decide),by simpa using turn.symm⟩
    refine ⟨block h 0,label_mem.2 ⟨v.frame,(member_one ..).2 ⟨mid,v.first (by decide)⟩⟩,?_⟩
    intro t ht
    obtain rfl : t=0 := by omega
    simp [wordAt]
  | n+2 =>
    obtain ⟨reg,stays⟩ := determined (by omega) v.path
    exact ⟨block h 0,label_mem.2 ⟨v.frame,(member_long (by omega) ..).2 ⟨reg,v.first (by omega)⟩⟩,
      fun t ht => (stays t ht).symm⟩

theorem represented {s : ℕ} {b : Picture 6 (width s)} (hb : b ∈ winners 6 (width s)) :
    ∃ p ∈ labels s, grid s p=b := by
  obtain ⟨g,ok,rfl⟩ := hb
  have h := characterization.2 ok
  obtain ⟨x,entry,same⟩ := choose_label h
  refine ⟨(_,x),entry,?_⟩
  funext i j
  apply Eq.trans _ (OddFrameRecovery.recovered h i j.isLt)
  change draw s (frame h) (wordAt s x) i j=draw s (frame h) (block h) i j
  unfold draw
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | rw [same _ (by omega)]

theorem distinguishes {s : ℕ} {p q : ℕ×ℕ} (hp : p ∈ labels s) (hq : q ∈ labels s)
    (eq : grid s p=grid s q) : p=q := by
  have pv := model_valid hp
  have qv := model_valid hq
  have pixels (i : Fin 6) (j : ℕ) (hj : j<width s) :
      draw s p.1 (wordAt s p.2) i j=draw s q.1 (wordAt s q.2) i j := congrFun (congrFun eq i) ⟨j,hj⟩
  apply Prod.ext
  · have e := frame_equal ⟨p.1,(frame_mem.1 pv.frame).1⟩ ⟨q.1,(frame_mem.1 qv.frame).1⟩ (fun i d =>
      (front _ _ _ _ d.isLt).symm.trans ((pixels i d (by have := d.isLt; unfold width; omega)).trans (front _ _ _ _ d.isLt)))
    exact congrArg Fin.val e
  · by_cases hz : s=0
    · subst s
      exact ((member_zero ..).1 (label_mem.1 hp).2).2.trans ((member_zero ..).1 (label_mem.1 hq).2).2.symm
    · have hs : 0<s := by omega
      have pBand : p.2 ∈ bands := by simpa [wordAt] using pv.path.alphabet 0 hs
      have qBand : q.2 ∈ bands := by simpa [wordAt] using qv.path.alphabet 0 hs
      apply band_equal pBand qBand
      intro i d
      have ht := d.isLt
      have mid := pixels i (BlackBands.index 0 d) (OddFrameExtraction.bound_index hs (by omega))
      simpa [inner _ _ _ hs ht,wordAt] using mid

end OddFrameModels
