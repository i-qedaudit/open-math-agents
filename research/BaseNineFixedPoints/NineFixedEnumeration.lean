import NineFixedClassification

/-! Exact enumeration at each width from the integer parameters. -/
namespace NineFixedEnumeration
open KaprekarDigits NineFixedNumbers NineFixedModel NineFixedClassification

/-- The free parameter c is positive, has the parity of w, and leaves room for s≥1. -/
def candidates (w : ℕ) := (Finset.range (w+1)).filter fun c => 0<c ∧ 15*c+2≤w ∧ c%2=w%2

abbrev Points (w : ℕ) := {n : ℕ // regular n ∧ step 9 n=n ∧ (Nat.digits 9 n).length=w}

private theorem admissible {w c : ℕ} (mem : c∈candidates w) :
    0<c ∧ 0<(w-15*c)/2 ∧ 2*((w-15*c)/2)+15*c=w := by
  have h := (Finset.mem_filter.mp mem).2
  omega

private def fromParameter (w : ℕ) (a : ↥(candidates w)) : Points w :=
  ⟨number ((w-15*a.val)/2) (core a.val), by
    obtain ⟨hc,hs,size⟩ := admissible a.property
    obtain ⟨ready,fx⟩ := core_fixed hc
    obtain ⟨_,hist,point⟩ := realize hs ready fx
    exact ⟨regular_full hs hc hist,point,(width hist).trans size⟩⟩

noncomputable def widthEquiv (w : ℕ) : ↥(candidates w) ≃ Points w :=
  Equiv.ofBijective (fromParameter w) (by
    constructor
    · intro a b h
      obtain ⟨ha,sa,_⟩ := admissible a.property
      obtain ⟨hb,sb,_⟩ := admissible b.property
      exact Subtype.ext ((NineFixedClassification.injective sa ha sb hb (congrArg Subtype.val h)).2)
    · intro n
      obtain ⟨s,c,hs,hc,id⟩ := (classification n.val).mp ⟨n.property.1,n.property.2.1⟩
      obtain ⟨ready,fx⟩ := core_fixed hc
      have hist : histogram n.val=full s c := id ▸ (realize hs ready fx).2.1
      have size := (width hist).symm.trans n.property.2.2
      have mem : c∈candidates w := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (by omega),hc,by omega,by omega⟩
      refine ⟨⟨c,mem⟩,Subtype.ext ?_⟩
      change number ((w-15*c)/2) (core c)=n.val
      rw [show (w-15*c)/2=s by omega,← id])

theorem count_width (w : ℕ) : Nat.card (Points w)=(candidates w).card := by
  rw [← Nat.card_congr (widthEquiv w)]
  simp

end NineFixedEnumeration
