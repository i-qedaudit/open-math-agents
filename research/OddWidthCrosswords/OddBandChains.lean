import OddFrameData

/-! A path of two or more bands has one live first band and a single repeated interior band. -/
namespace OddBandChains
open OddFrameData

def wordAt (s x t : ℕ) := if t=0 then x else if t=s-1 then mirror x else core x

structure Path (s : ℕ) (a : ℕ → ℕ) : Prop where
  alphabet : ∀ t<s, a t ∈ bands
  reflection : ∀ t<s, a (s-1-t)=mirror (a t)
  consecutive : ∀ t, t+1<s → join (a t) (a (t+1))=true

theorem core_constant {s : ℕ} {a : ℕ → ℕ} (p : Path s a) {t : ℕ} (ht : t<s) :
    core (a t)=core (a 0) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ((edge_type _ (p.alphabet _ (by omega)) _ (p.alphabet _ ht) (p.consecutive t ht)).2).trans (ih (by omega))

theorem determined {s : ℕ} (hs : 2 ≤ s) {a : ℕ → ℕ} (p : Path s a) :
    a 0 ∈ live ∧ ∀ t<s, a t=wordAt s (a 0) t := by
  have members := p.alphabet
  have first := (edge_type _ (members 0 (by omega)) _ (members 1 (by omega)) (p.consecutive 0 (by omega))).1
  refine ⟨first,?_⟩
  intro t ht
  unfold wordAt
  split
  · rename_i eq
    rw [eq]
  · split
    · rename_i eq
      subst t
      simpa using p.reflection 0 (by omega)
    · have here := (edge_type _ (members t ht) _ (members (t+1) (by omega)) (p.consecutive t (by omega))).1
      have prev := p.consecutive (t-1) (by omega)
      rw [show t-1+1=t by omega] at prev
      exact (passes _ (members (t-1) (by omega)) _ (members t ht) prev here).trans (core_constant p (by omega))

theorem live_mem {x : ℕ} (hx : x ∈ live) : x ∈ bands := by
  rw [←live_exact] at hx
  exact (List.mem_filter.1 hx).1

theorem model {s x : ℕ} (hs : 2 ≤ s) (hx : x ∈ live) : Path s (wordAt s x) := by
  have xBand := live_mem hx
  obtain ⟨ref,refMem,_⟩ := all_ink x xBand
  obtain ⟨coreMem,coreMirror,_,joinPair,joinLeft,joinCore,joinRight⟩ := repeatable x hx
  constructor
  · intro t _
    unfold wordAt
    split <;> first | exact xBand | split <;> assumption
  · intro t ht
    by_cases zero : t=0
    · subst t
      simp [wordAt,show s-1 ≠ 0 by omega]
    · by_cases last : t=s-1
      · subst t
        simp [wordAt,zero,ref]
      · simp [wordAt,zero,last,show s-1-t ≠ 0 by omega,show s-1-t ≠ s-1 by omega,coreMirror]
  · intro t ht
    have first : wordAt s x 0=x := by simp [wordAt]
    have endVal {j : ℕ} (hj : j=s-1) : wordAt s x j=mirror x := by
      rw [wordAt,if_neg (by omega),if_pos hj]
    have inner {j : ℕ} (hj : j ≠ 0) (hk : j ≠ s-1) : wordAt s x j=core x := by
      rw [wordAt,if_neg hj,if_neg hk]
    by_cases zero : t=0
    · subst t
      rw [first]
      by_cases last : 0+1=s-1
      · rw [endVal last]
        exact joinPair
      · rw [inner (by decide : 0+1 ≠ 0) last]
        exact joinLeft
    · rw [inner zero (by omega)]
      by_cases last : t+1=s-1
      · rw [endVal last]
        exact joinRight
      · rw [inner (by omega : t+1 ≠ 0) last]
        exact joinCore

end OddBandChains
