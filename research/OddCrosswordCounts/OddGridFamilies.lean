import OddGridTrims

/-! Partition the original grids according to the center color and the two trim lengths. -/
namespace OddGridFamilies
open OddGridGeometry OddGridProfiles OddGridEncoding OddDiagrams OddGridTrims OddPairWords
open OddCenterCount OddBaseCount

def maxTrim (m : ℕ) := m-m/2
abbrev Trim (m : ℕ) := Fin (maxTrim m+1)
abbrev BlackFamily (m : ℕ) := {p : Pairs m // ¬EmptySide p}
abbrev Cases (m : ℕ) := BlackFamily m ⊕ (Σ u : Trim m, Σ v : Trim m, WhiteFamily m u v)

def radius {m : ℕ} (u : Trim m) : Fin (m+1) := ⟨m-u.val, by omega⟩

def blackData {m : ℕ} (p : BlackFamily m) : Data m :=
  ⟨p.val.val.1,p.val.val.2,⟨m,by omega⟩,⟨m,by omega⟩,false⟩

def whiteData {m : ℕ} (u v : Trim m) (p : WhiteFamily m u v) : Data m :=
  ⟨p.val.1,p.val.2,radius u,radius v,true⟩

theorem black_local {m : ℕ} (hm : 0 < m) (p : BlackFamily m) : Local (blackData p) := by
  have prof := (full_axes_iff hm p.val.val.1 p.val.val.2).mpr p.val.prop
  refine ⟨rfl,rfl,prof.1,prof.2,Or.inr ⟨?_,?_⟩⟩
  · exact fun h => p.prop (Or.inl h)
  · exact fun h => p.prop (Or.inr h)

theorem white_local {m : ℕ} (u v : Trim m) (p : WhiteFamily m u v) : Local (whiteData u v p) := by
  have allow (w : Trim m) : m ≤ 2*(m-w.val)+1 := by
    have h := w.isLt
    unfold maxTrim at h
    omega
  exact ⟨allow u,allow v,p.prop.1,p.prop.2,Or.inl rfl⟩

def combine {m : ℕ} (hm : 0 < m) : Cases m → {d : Data m // Local d}
  | .inl p => ⟨blackData p,black_local hm p⟩
  | .inr ⟨u,v,p⟩ => ⟨whiteData u v p,white_local u v p⟩

theorem radius_inj {m : ℕ} : Function.Injective (@radius m) := by
  intro u v e
  have l := congrArg Fin.val e
  change m-u.val=m-v.val at l
  have hu := u.isLt
  have hv := v.isLt
  unfold maxTrim at hu hv
  exact Fin.ext (by omega)

theorem combine_inj {m : ℕ} (hm : 0 < m) : Function.Injective (combine hm) := by
  rintro (a|⟨u,v,a⟩) (b|⟨x,y,b⟩) e
  · have ca := congrArg (fun z : {d : Data m // Local d} => z.val.nw) e
    have cb := congrArg (fun z : {d : Data m // Local d} => z.val.ne) e
    exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Prod.ext ca cb)))
  · exact False.elim (Bool.noConfusion (congrArg (fun z : {d : Data m // Local d} => z.val.center) e))
  · exact False.elim (Bool.noConfusion (congrArg (fun z : {d : Data m // Local d} => z.val.center) e))
  · have eu : u=x := radius_inj (congrArg (fun z : {d : Data m // Local d} => z.val.vertical) e)
    have ev : v=y := radius_inj (congrArg (fun z : {d : Data m // Local d} => z.val.horizontal) e)
    subst x y
    have ca := congrArg (fun z : {d : Data m // Local d} => z.val.nw) e
    have cb := congrArg (fun z : {d : Data m // Local d} => z.val.ne) e
    have ab : a=b := Subtype.ext (Prod.ext ca cb)
    subst b
    rfl

theorem combine_surj {m : ℕ} (hm : 0 < m) : Function.Surjective (combine hm) := by
  rintro ⟨⟨a,b,vr,hr,z⟩,localRules⟩
  rcases localRules with ⟨av,ah,rows,cols,conn⟩
  cases z with
  | false =>
    change vr.val=m at av
    change hr.val=m at ah
    change profile a b vr.val at rows
    change profile (flip a) (flip b) hr.val at cols
    rw [av] at rows
    rw [ah] at cols
    have base : compatible a b := (full_axes_iff hm a b).mp ⟨rows,cols⟩
    have both : a ≠ blank m m ∧ b ≠ blank m m := conn.resolve_left (by change ¬false=true; decide)
    let p : BlackFamily m := ⟨⟨(a,b),base⟩,fun bad => bad.elim both.1 both.2⟩
    refine ⟨Sum.inl p,Subtype.ext ?_⟩
    change Data.mk a b ⟨m,Nat.lt_succ_self m⟩ ⟨m,Nat.lt_succ_self m⟩ false = Data.mk a b vr hr false
    exact congrArg₂ (fun x y => Data.mk a b x y false) (Fin.ext av.symm) (Fin.ext ah.symm)
  | true =>
    change m ≤ 2*vr.val+1 at av
    change m ≤ 2*hr.val+1 at ah
    let u : Trim m := ⟨m-vr.val,by unfold maxTrim; omega⟩
    let v : Trim m := ⟨m-hr.val,by unfold maxTrim; omega⟩
    have uv : m-u.val=vr.val := by dsimp [u]; omega
    have vh : m-v.val=hr.val := by dsimp [v]; omega
    let p : WhiteFamily m u v := ⟨(a,b),by
      change profile a b (m-u.val) ∧ profile (flip a) (flip b) (m-v.val)
      rw [uv,vh]
      exact ⟨rows,cols⟩⟩
    refine ⟨Sum.inr ⟨u,v,p⟩,Subtype.ext ?_⟩
    change Data.mk a b (radius u) (radius v) true = Data.mk a b vr hr true
    exact congrArg₂ (fun x y => Data.mk a b x y true) (Fin.ext uv) (Fin.ext vh)

noncomputable def puzzleCases {m : ℕ} (hm : 2 ≤ m) : {g : Board // Rules m g} ≃ Cases m :=
  (admissibleEquiv (by omega)).trans ((Equiv.subtypeEquivRight (rules_iff hm)).trans
    (Equiv.ofBijective (combine (by omega)) ⟨combine_inj _,combine_surj _⟩).symm)

end OddGridFamilies
