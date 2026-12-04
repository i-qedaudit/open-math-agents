import OddOrbitInequality

/-! A width shift for the regular fixed points satisfying the cumulative inequality. -/
namespace OddInequalityShift
open KaprekarDigits LiftCore LiftBags LiftFamily FixedSubgroup OddFixedFrame
open OddFixedDecompose OddFixedClassification OddFixedConsequences DyadicFixedNatural
open TwentyOneFixedInequality OddOrbitInequality

theorem add_allowed {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (odd : Odd t) (q : Bag) :
    allowed a t (q+multiples a t) ↔ allowed a t q := by
  obtain ⟨ng,db⟩ := invariants ha ht odd
  change (multiples a t).map (negDigit (a*t))=multiples a t at ng
  simp only [allowed,symmetric,Multiset.map_add,ng,db,add_right_cancel_iff]
  constructor
  · rintro ⟨supp,rest⟩
    exact ⟨fun j hj => supp j (Multiset.mem_add.mpr (Or.inl hj)),rest⟩
  · rintro ⟨supp,rest⟩
    exact ⟨fun j hj => (Multiset.mem_add.mp hj).elim (supp j) id,rest⟩

/-- Increasing every orbit weight once is a bijection onto the passing parameters. -/
def parameterEquiv {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (odd : Odd t) :
    {q : Bag // allowed a t q} ≃ {q : Bag // allowed a t q ∧ multiples a t ≤ q} where
  toFun q := ⟨q.val+multiples a t,(add_allowed ha ht odd _).mpr q.property,le_add_self⟩
  invFun p := ⟨p.val-multiples a t,(add_allowed ha ht odd _).mp
    (by rw [tsub_add_cancel_of_le p.property.2]; exact p.property.1)⟩
  left_inv q := Subtype.ext (add_tsub_cancel_right _ _)
  right_inv p := Subtype.ext (tsub_add_cancel_of_le p.property.2)

theorem shifted_parameters {v t s c n : ℕ} (ht : 0 < t) (odd : Odd t) (hs : 0 < s) (hc : 0 < c) :
    let a := 2^(v+1)
    let B := a*t
    ((countsAtLeast B s c n ∧ step (B+1) n=n) ∧ inequality B (count B n)) ↔
      ∃! q : Bag, allowed a t q ∧ n=integer a t s c (q+multiples a t) := by
  let a := 2^(v+1)
  let H := multiples a t
  have ha : 0 < a := pow_pos (by decide) _
  constructor
  · rintro ⟨point,good⟩
    obtain ⟨r,⟨ok,eq⟩,_⟩ := (classification ht odd hs hc n).mp point
    subst n
    have full := (inequality_iff ht odd hs hc ok).mp good
    have restore : r-H+H=r := tsub_add_cancel_of_le full
    have before := (add_allowed ha ht odd (r-H)).mp (by change allowed a t (r-H+H); rwa [restore])
    refine ⟨r-H,⟨before,by rw [restore]⟩,?_⟩
    rintro p ⟨allowedP,same⟩
    have both := parameter_injective ht odd hs hc ok ((add_allowed ha ht odd p).mpr allowedP) same
    change r=p+H at both
    rw [both,add_tsub_cancel_right]
  · rintro ⟨q,⟨ok,rfl⟩,_⟩
    have added := (add_allowed ha ht odd q).mpr ok
    exact ⟨(realize_parameter ht odd hs hc added).2,(inequality_iff ht odd hs hc added).mpr le_add_self⟩

theorem shifted_width {v t s c : ℕ} (ht : 0 < t) (odd : Odd t) (hs : 0 < s) (hc : 0 < c)
    {q : Bag} (ok : allowed (2^(v+1)) t q) :
    let a := 2^(v+1)
    let b := a*t+1
    (Nat.digits b (integer a t s c (q+multiples a t))).length=
      (Nat.digits b (integer a t s c q)).length+(t-1) := by
  let a := 2^(v+1)
  have ha : 0 < a := pow_pos (by decide) _
  have added := (add_allowed ha ht odd q).mpr ok
  have old := width ht odd hs hc ok
  have new := width ht odd hs hc added
  dsimp only at old new ⊢
  rw [new,old,Multiset.card_add,multiples_card]
  omega

theorem minimum {v t s c : ℕ} (ht : 0 < t) (odd : Odd t) (hs : 0 < s) (hc : 0 < c) :
    let a := 2^(v+1)
    let B := a*t
    let w := 2*s+c*(2*B-t)+(t-1)
    (∀ n : ℕ, countsAtLeast B s c n → step (B+1) n=n → inequality B (count B n) →
      w ≤ (Nat.digits (B+1) n).length) ∧
    ∃! n : ℕ, (countsAtLeast B s c n ∧ step (B+1) n=n) ∧
      inequality B (count B n) ∧ (Nat.digits (B+1) n).length=w := by
  let a := 2^(v+1)
  let B := a*t
  let w := 2*s+c*(2*B-t)+(t-1)
  let H := multiples a t
  have form {q : Bag} (ok : allowed a t q) :
      (Nat.digits (B+1) (integer a t s c (q+H))).length=w+q.card := by
    have shift := shifted_width ht odd hs hc ok
    have orig := width ht odd hs hc ok
    change (Nat.digits (B+1) (integer a t s c (q+H))).length=
      (Nat.digits (B+1) (integer a t s c q)).length+(t-1) at shift
    change (Nat.digits (B+1) (integer a t s c q)).length=2*s+c*(2*B-t)+q.card at orig
    dsimp [w]
    omega
  have zero := zero_allowed a t
  have minok := (add_allowed (show 0 < a from pow_pos (by decide) _) ht odd 0).mpr zero
  change allowed a t (0+H) at minok
  have minpoint := (realize_parameter ht odd hs hc minok).2
  have pass := (inequality_iff ht odd hs hc minok).mpr (show H ≤ 0+H from le_add_self)
  constructor
  · intro n data fix ok
    obtain ⟨q,⟨hq,eq⟩,_⟩ := (shifted_parameters ht odd hs hc (n:=n)).mp ⟨⟨data,fix⟩,ok⟩
    change w ≤ (Nat.digits (B+1) n).length
    rw [eq,form hq]
    omega
  · refine ⟨integer a t s c (0+H),⟨minpoint,pass,by simpa only [Multiset.card_zero,add_zero] using form zero⟩,?_⟩
    rintro n ⟨point,good,size⟩
    obtain ⟨q,⟨hq,eq⟩,_⟩ := (shifted_parameters ht odd hs hc (n:=n)).mp ⟨point,good⟩
    rw [eq,form hq] at size
    have empty : q=0 := Multiset.card_eq_zero.mp (by change w+q.card=w at size; omega)
    simpa only [empty] using eq

theorem minimum_unit {v t s : ℕ} (ht : 0 < t) (odd : Odd t) (hs : 0 < s) :
    let B := 2^(v+1)*t
    let w := 2*s+2*B-1
    (∀ n : ℕ, unitIndex B s n → step (B+1) n=n → inequality B (count B n) →
      w ≤ (Nat.digits (B+1) n).length) ∧
    ∃! n : ℕ, (unitIndex B s n ∧ step (B+1) n=n) ∧
      inequality B (count B n) ∧ (Nat.digits (B+1) n).length=w := by
  let B := 2^(v+1)*t
  have big : t ≤ B := Nat.le_mul_of_pos_left t (pow_pos (by decide) _)
  have same : 2*s+(2*B-t)+(t-1)=2*s+2*B-1 := by omega
  have result := minimum (v:=v) ht odd hs (by decide : 0 < 1)
  dsimp only [B] at same
  dsimp only at result ⊢
  simpa only [unit_iff hs,one_mul,same] using result

end OddInequalityShift
