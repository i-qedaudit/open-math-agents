import OddBorders
import OddMarkedPaths

/-! Encode each proper quadrant by a word with its two outside margins as letter counts. -/
namespace OddPairWords
open OddDiagrams OddBorders OddMarkedPaths

abbrev Proper (m : ℕ) := {d : Shape m m // d ≠ full m m}
abbrev Key (m : ℕ) := Fin m × Fin m
abbrev ShortWords (m : ℕ) := {l : List Bool // l.count true < m ∧ l.count false < m}

noncomputable def margin {m : ℕ} (d : Proper m) : Key m :=
  (⟨m-1-lastWidth d.val,by have h := proper_edges d.val d.prop; omega⟩,
   ⟨m-1-lastHeight d.val,by have h := proper_edges d.val d.prop; omega⟩)

def letters {m : ℕ} (w : ShortWords m) : Key m :=
  (⟨w.val.count true,w.prop.1⟩,⟨w.val.count false,w.prop.2⟩)

noncomputable def marginFiber {m : ℕ} (q : Key m) :
    {d : Proper m // margin d=q} ≃
    {d : Shape m m // lastWidth d=m-1-q.1.val ∧ lastHeight d=m-1-q.2.val} := by
  let forward (d : {d : Proper m // margin d=q}) :
      {d : Shape m m // lastWidth d=m-1-q.1.val ∧ lastHeight d=m-1-q.2.val} := by
    have e1 := congrArg (fun k : Key m => k.1.val) d.prop
    have e2 := congrArg (fun k : Key m => k.2.val) d.prop
    change m-1-lastWidth d.val.val=q.1.val at e1
    change m-1-lastHeight d.val.val=q.2.val at e2
    have b := proper_edges d.val.val d.val.prop
    exact ⟨d.val.val,by omega,by omega⟩
  let back (d : {d : Shape m m // lastWidth d=m-1-q.1.val ∧ lastHeight d=m-1-q.2.val}) :
      {d : Proper m // margin d=q} := by
    have hq := q.1.isLt
    have hq' := q.2.isLt
    have proper : d.val ≠ full m m := by
      intro dd
      have e := d.prop.1
      rw [dd,width_full (by omega)] at e
      omega
    refine ⟨⟨d.val,proper⟩,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change m-1-lastWidth d.val = q.1.val
      rw [d.prop.1]; omega
    · change m-1-lastHeight d.val = q.2.val
      rw [d.prop.2]; omega
  exact ⟨forward,back,fun _ => rfl,fun _ => rfl⟩

def lettersFiber {m : ℕ} (q : Key m) : {w : ShortWords m // letters w=q} ≃ Words q.1 q.2 := by
  let forward (w : {w : ShortWords m // letters w=q}) : Words q.1 q.2 :=
    ⟨w.val.val,congrArg (fun k : Key m => k.1.val) w.prop,
      congrArg (fun k : Key m => k.2.val) w.prop⟩
  let back (w : Words q.1 q.2) : {w : ShortWords m // letters w=q} :=
    ⟨⟨w.val,by rw [w.prop.1]; exact q.1.isLt,by rw [w.prop.2]; exact q.2.isLt⟩,
      Prod.ext (Fin.ext w.prop.1) (Fin.ext w.prop.2)⟩
  exact ⟨forward,back,fun _ => rfl,fun _ => rfl⟩

noncomputable def codeFiber {m : ℕ} (q : Key m) :
    {d : Proper m // margin d=q} ≃ {w : ShortWords m // letters w=q} :=
  (marginFiber q).trans ((fiber q.1.isLt q.2.isLt).trans
    ((diagramWords q.1 q.2).trans (lettersFiber q).symm))

noncomputable def encode (m : ℕ) : Proper m ≃ ShortWords m :=
  (Equiv.sigmaFiberEquiv margin).symm.trans
    ((Equiv.sigmaCongrRight (fun q : Key m => codeFiber q)).trans (Equiv.sigmaFiberEquiv letters))

theorem letters_encode {m : ℕ} (d : Proper m) : letters (encode m d) = margin d :=
  (codeFiber (margin d) ⟨d,rfl⟩).prop

def compatible {m : ℕ} (a b : Shape m m) : Prop :=
  m-1 ≤ lastWidth a+lastWidth b ∧ m-1 ≤ lastHeight a+lastHeight b

def boundedPair (m : ℕ) := {p : List Bool × List Bool //
  (p.1++p.2).count true < m ∧ (p.1++p.2).count false < m}

noncomputable def properPairs (m : ℕ) :
    {p : Proper m × Proper m // compatible p.1.val p.2.val} ≃ boundedPair m := by
  let good (p : ShortWords m × ShortWords m) :=
    (p.1.val++p.2.val).count true < m ∧ (p.1.val++p.2.val).count false < m
  let mapped := Equiv.prodCongr (encode m) (encode m)
  have equiv (p : Proper m × Proper m) : compatible p.1.val p.2.val ↔ good (mapped p) := by
    have ca := letters_encode p.1
    have cb := letters_encode p.2
    have e1 := congrArg (fun k : Key m => k.1.val) ca
    have e2 := congrArg (fun k : Key m => k.2.val) ca
    have e3 := congrArg (fun k : Key m => k.1.val) cb
    have e4 := congrArg (fun k : Key m => k.2.val) cb
    change ((encode m p.1).val).count true = m-1-lastWidth p.1.val at e1
    change ((encode m p.1).val).count false = m-1-lastHeight p.1.val at e2
    change ((encode m p.2).val).count true = m-1-lastWidth p.2.val at e3
    change ((encode m p.2).val).count false = m-1-lastHeight p.2.val at e4
    have ba := proper_edges p.1.val p.1.prop
    have bb := proper_edges p.2.val p.2.prop
    unfold compatible
    change _ ↔ (((encode m p.1).val++(encode m p.2).val).count true < m ∧
      ((encode m p.1).val++(encode m p.2).val).count false < m)
    simp only [List.count_append,e1,e2,e3,e4]
    omega
  apply ((mapped.subtypeEquiv equiv)).trans
  refine {
    toFun := fun p => ⟨(p.val.1.val,p.val.2.val),p.prop⟩
    invFun := fun p => ?_
    left_inv := ?_
    right_inv := ?_ }
  · obtain ⟨⟨l,r⟩,bound⟩ := p
    change (l++r).count true < m ∧ (l++r).count false < m at bound
    simp only [List.count_append] at bound
    exact ⟨(⟨l,by omega,by omega⟩,⟨r,by omega,by omega⟩),by
      change (l++r).count true < m ∧ (l++r).count false < m
      simpa only [List.count_append] using bound⟩
  · rintro ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,_⟩; rfl
  · rintro ⟨⟨_,_⟩,_⟩; rfl

def group (m : ℕ) : boundedPair m ≃ Σ x : Fin m, Σ y : Fin m, Splits x y := by
  let forward (p : boundedPair m) : Σ x : Fin m, Σ y : Fin m, Splits x y :=
    ⟨⟨(p.val.1++p.val.2).count true,p.prop.1⟩,
     ⟨(p.val.1++p.val.2).count false,p.prop.2⟩,⟨p.val,rfl,rfl⟩⟩
  let back : (Σ x : Fin m, Σ y : Fin m, Splits x y) → boundedPair m
    | ⟨x,y,p⟩ => ⟨p.val,by rw [p.prop.1]; exact x.isLt,by rw [p.prop.2]; exact y.isLt⟩
  refine ⟨forward,back,fun _ => rfl,?_⟩
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩,⟨p,px,py⟩⟩
  dsimp only at px py
  subst x y
  rfl

end OddPairWords
