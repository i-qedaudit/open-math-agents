import ElevenSpecialCatalogue
import OddFixedConsequences

/-! Three surviving shapes have every digit and a strict excess of tens over zeros. -/
namespace ElevenSpecialRegular
open KaprekarNatural NinePairs NestedKaprekarBands KaprekarBoxCertificate
open ElevenFixedWeights ElevenSpecialBoxes OddFixedFrame OddFixedConsequences

def regularPattern (s : Shape) : Bool :=
  (s.2 == some 5) &&
  alphabet.all (fun d => s.1.any fun e => decide (d=e.1 ∨ d=e.2)) &&
  s.1.all (fun e => decide ((e.1=0 → e.2=10) ∧ e.2≠0)) &&
  s.1.contains (1,10)

def fourLong : Shape := ([(1,8),(2,8),(3,7),(4,7),(4,6)],none)
def fourShort : Shape := ([(1,8),(3,7),(4,7),(4,6)],none)
def nineShape : Shape := ([(1,10),(2,9),(3,8),(5,7)],some 5)
def twoShape : Shape := ([(3,7)],none)
def exceptional : List Shape := [fourLong,fourShort,nineShape,twoShape]

theorem alternatives {s : Shape} (h : s ∈ catalog) : regularPattern s=true ∨ s ∈ exceptional := by
  have checked : catalog.all (fun t => regularPattern t || exceptional.contains t)=true := by decide +kernel
  simpa only [Bool.or_eq_true,List.contains_iff_mem] using List.all_eq_true.mp checked s h

private theorem has_ends {e : Edge} {rs : List Band} (positive : copiesPositive rs)
    (inWord : e ∈ edges rs) (m : ℤ) (z : ℕ) :
    e.1 ∈ source m z rs ∧ e.2 ∈ source m z rs := by
  induction rs with
  | nil => simp [edges] at inWord
  | cons r rs ih =>
    have pos := (positive r (by simp)).ne'
    have p : copiesPositive rs := fun q h => positive q (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp inWord with eq|inner
    · subst e
      simp [source,edge,pos]
    · obtain ⟨a,b⟩ := ih p inner
      exact ⟨by simp [source,a],by simp [source,b]⟩

private def copiesAt (r : Band) (d : ℤ) :=
  (if r.low=d then r.copies else 0)+(if r.high=d then r.copies else 0)

private theorem cons_count (r : Band) (rs : List Band) (m d : ℤ) (z : ℕ) :
    (source m z (r::rs)).count d=copiesAt r d+(source m z rs).count d := by
  simp [source,copiesAt,List.count_replicate,add_comm,add_left_comm]

private theorem end_counts {rs : List Band} (pos : copiesPositive rs) (z : ℕ)
    (rule : ∀ e ∈ edges rs, (e.1=0 → e.2=10) ∧ e.2≠0) :
    (source 5 z rs).count 0 ≤ (source 5 z rs).count 10 ∧
    ((1,10) ∈ edges rs → (source 5 z rs).count 0 < (source 5 z rs).count 10) := by
  induction rs with
  | nil => simp [source,edges,List.count_replicate]
  | cons r rs ih =>
    have rp := pos r (by simp)
    have p : copiesPositive rs := fun q h => pos q (List.mem_cons_of_mem _ h)
    obtain ⟨weak,strict⟩ := ih p (fun e he => rule e (List.mem_cons_of_mem _ he))
    obtain ⟨h₁,h₂⟩ := rule (edge r) (List.mem_cons_self ..)
    change r.low=0 → r.high=10 at h₁
    change r.high≠0 at h₂
    have w : copiesAt r 0 ≤ copiesAt r 10 := by
      by_cases a : r.low=0
      · simp [copiesAt,a,h₁ a]
      · simp [copiesAt,a,h₂]
    have t : (1,10)=edge r → copiesAt r 0 < copiesAt r 10 := by
      intro eq
      obtain ⟨l,h⟩ := Prod.mk.inj eq
      change (1:ℤ)=r.low at l
      change (10:ℤ)=r.high at h
      simpa [copiesAt,← l,← h] using rp
    rw [cons_count,cons_count]
    refine ⟨by omega,?_⟩
    intro extra
    rcases List.mem_cons.mp extra with eq|inner
    · have := t eq; omega
    · have := strict inner; omega

theorem regular_of_pattern {n : ℕ} {rs : List Band} {m : ℤ} {z : ℕ}
    (positive : copiesPositive rs) (per : (digits 11 n).Perm (source m z rs))
    (h : regularPattern (edges rs,NestedKaprekarBands.midpoint m z)=true) : regular 10 n := by
  simp only [regularPattern,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,List.contains_iff_mem] at h
  obtain ⟨⟨⟨mid,inc⟩,ends⟩,extra⟩ := h
  have m5 : m=5 := by
    by_cases zz : z=0
    · simp [NestedKaprekarBands.midpoint,zz] at mid
    · simpa [NestedKaprekarBands.midpoint,zz] using mid
  subst m
  constructor
  · intro d lo hi
    obtain ⟨e,he,hd⟩ := inc d ((digit_mem d).mpr ⟨lo,hi⟩)
    obtain ⟨l,r⟩ := has_ends positive he 5 z
    apply Multiset.count_pos.mpr
    exact per.mem_iff.mpr (hd.elim (fun eq => eq ▸ l) (fun eq => eq ▸ r))
  · have countEnd : (digits 11 n).count 0 < (digits 11 n).count 10 := by
      rw [List.perm_iff_count.mp per 0,List.perm_iff_count.mp per 10]
      exact (end_counts positive z ends).2 extra
    simpa [hist,LiftBags.bag,Multiset.coe_count] using countEnd

end ElevenSpecialRegular
