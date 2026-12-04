import NineFixedRuns
import NineFixedModel

/-! Complete classification of the regular fixed points in base nine. -/
namespace NineFixedClassification
open KaprekarDigits KaprekarWidth LiftCore LiftBags LiftRegular NineTable NineFixedNumbers NineFixedModel

theorem classify_core {x : Bag} (bd : bounded 8 (asc x))
    (pos : ∀ j : ℕ, 0 < j → j≤8 → 0 < x.count (j:ℤ)) (fx : advance 8 x=x) :
    x=core (x.count 8) := by
  have form := NineFixedShape.symmetry bd fx
  have readyBound : bounded 8 (asc (profile (x.count 1) (x.count 2) (x.count 3) (x.count 4) (x.count 8))) := by
    rwa [← form]
  have fixedProfile : advance 8 (profile (x.count 1) (x.count 2) (x.count 3) (x.count 4) (x.count 8)) =
      profile (x.count 1) (x.count 2) (x.count 3) (x.count 4) (x.count 8) := by
    rwa [← form]
  have h (j : ℕ) (hj : 0 < j) (le : j≤8) : 0 < x.count (j:ℤ) := pos j hj le
  have middle := NineFixedShape.center_bound (h 4 (by decide) (by decide)) readyBound fixedProfile
  obtain ⟨a,b,c,d⟩ := NineFixedRuns.classify_runs (h 1 (by decide) (by decide))
    (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide)) (h 8 (by decide) (by decide)) middle fixedProfile
  norm_num at a b c d
  rw [a,b,c,d] at form
  exact form

/-- Every regular fixed point is exactly one of the two-parameter family of ordinary integers. -/
theorem classification (n : ℕ) :
    (regular n ∧ step 9 n=n) ↔ ∃ s c : ℕ, 0<s ∧ 0<c ∧ n=number s (core c) := by
  constructor
  · rintro ⟨reg,fix⟩
    obtain ⟨s,x,hs,bd,pos,hist⟩ := split_regular reg
    obtain ⟨_,fx,actual⟩ := NineFixedCore.necessary (B:=8) (by decide) hs bd hist fix
    let c := x.count 8
    have hc : 0<c := pos 8 (by decide) (by decide)
    have eq : x=core c := classify_core bd pos fx
    obtain ⟨ready,fixedCore⟩ := core_fixed hc
    refine ⟨s,c,hs,hc,digits_inj ?_⟩
    change KaprekarNatural.digits 9 n=word s x at actual
    rw [eq] at actual
    exact actual.trans (realize hs ready fixedCore).1.symm
  · rintro ⟨s,c,hs,hc,rfl⟩
    obtain ⟨ready,fx⟩ := core_fixed hc
    obtain ⟨_,hist,fix⟩ := realize hs ready fx
    exact ⟨regular_full hs hc hist,fix⟩

/-- The parameters can be recovered from the multiplicities of zero and eight. -/
theorem injective {s c t d : ℕ} (hs : 0<s) (hc : 0<c) (ht : 0<t) (hd : 0<d)
    (same : number s (core c)=number t (core d)) : s=t ∧ c=d := by
  obtain ⟨r,f⟩ := core_fixed hc
  obtain ⟨u,g⟩ := core_fixed hd
  have left : histogram (number s (core c))=full s c := (realize hs r f).2.1
  have right : histogram (number t (core d))=full t d := (realize ht u g).2.1
  exact parameters (left.symm.trans ((congrArg histogram same).trans right))

/-- The unique primitive proper fixed point, in the authors' sense of Definition 9. -/
theorem primitive_iff (n : ℕ) : (step 9 n=n ∧ primitiveProper 9 n) ↔ n=n17 := by
  constructor
  · rintro ⟨fix,x,bd,proper,hist⟩
    change bounded 8 (asc x) at bd
    change properCore 8 x at proper
    change histogram n={0}+x+{8} at hist
    have frameHist : histogram n=1 • {0}+x+1 • {8} := by simpa using hist
    obtain ⟨_,fx,actual⟩ := NineFixedCore.necessary (B:=8) (by decide) (s:=1) (by decide) bd frameHist fix
    have form := classify_core bd proper.1 fx
    have unit := proper_scale proper form
    rw [unit] at form
    change KaprekarNatural.digits 9 n=word 1 x at actual
    rw [form] at actual
    obtain ⟨ready,f⟩ := core_fixed (c:=1) (by decide)
    exact (digits_inj (actual.trans (realize (s:=1) (by decide) ready f).1.symm)).trans identifies
  · rintro rfl
    exact point17

end NineFixedClassification
