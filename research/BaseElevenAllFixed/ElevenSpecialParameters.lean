import ElevenSpecialRegular
import ElevenSpecialNumbers

/-! Solve the linear balance equations on the four exceptional nested shapes. -/
namespace ElevenSpecialParameters
open NinePairs NestedKaprekarBands KaprekarFixedBalance KaprekarBandRealization
open ElevenSpecialNumbers ElevenSpecialRegular

def balances (rs : List Band) (m : ℤ) (z : ℕ) :=
  ∀ f : ℤ → ℤ, totalLoss 10 f rs+(z:ℤ)*(f m-f 10)=correction 10 f (edges rs)

private theorem uncons {rs : List Band} {l h : ℤ} {es : List Edge}
    (eq : edges rs=(l,h)::es) :
    ∃ k rest, rs=⟨l,h,k⟩::rest ∧ edges rest=es := by
  cases rs with
  | nil => simp [edges] at eq
  | cons r rs =>
    obtain ⟨a,b,k⟩ := r
    change (a,b)::edges rs=(l,h)::es at eq
    obtain ⟨first,tail⟩ := List.cons.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
    exact ⟨k,rs,rfl,tail⟩

private theorem fourLong_word {rs : List Band} {m : ℤ} {z : ℕ} (bal : balances rs m z)
    (shape : (edges rs,NestedKaprekarBands.midpoint m z)=fourLong) :
    ∃ ix, source m z rs=inputWord ix := by
  obtain ⟨coords0,center⟩ := Prod.mk.inj shape
  clear shape
  change edges rs=[(1,8),(2,8),(3,7),(4,7),(4,6)] at coords0
  change NestedKaprekarBands.midpoint m z=none at center
  have zz : z=0 := by
    by_contra nz
    simp [NestedKaprekarBands.midpoint,nz] at center
  subst z
  obtain ⟨p0,t0,rfl,coords1⟩ := uncons coords0
  obtain ⟨p1,t1,rfl,coords2⟩ := uncons coords1
  obtain ⟨p2,t2,rfl,coords3⟩ := uncons coords2
  obtain ⟨p3,t3,rfl,coords4⟩ := uncons coords3
  obtain ⟨p4,t4,rfl,coords5⟩ := uncons coords4
  have empty : t4=[] := by simpa [edges] using coords5
  subst t4
  have h1 := bal (indicator 1)
  have h2 := bal (indicator 2)
  have h3 := bal (indicator 3)
  have h7 := bal (indicator 7)
  norm_num [totalLoss,edges,edge,loss,gap,correction,largest,smallest,indicator] at h1 h2 h3 h7
  refine ⟨.four p1,?_⟩
  have eq0 : p0=1 := by omega
  have eq2 : p2=1 := by omega
  have eq3 : p3=1 := by omega
  have eq4 : p4=p1+1 := by omega
  rw [eq0,eq2,eq3,eq4]
  rfl

private theorem fourShort_word {rs : List Band} {m : ℤ} {z : ℕ} (bal : balances rs m z)
    (shape : (edges rs,NestedKaprekarBands.midpoint m z)=fourShort) :
    ∃ ix, source m z rs=inputWord ix := by
  obtain ⟨coords0,center⟩ := Prod.mk.inj shape
  clear shape
  change edges rs=[(1,8),(3,7),(4,7),(4,6)] at coords0
  change NestedKaprekarBands.midpoint m z=none at center
  have zz : z=0 := by
    by_contra nz
    simp [NestedKaprekarBands.midpoint,nz] at center
  subst z
  obtain ⟨p0,t0,rfl,coords1⟩ := uncons coords0
  obtain ⟨p1,t1,rfl,coords2⟩ := uncons coords1
  obtain ⟨p2,t2,rfl,coords3⟩ := uncons coords2
  obtain ⟨p3,t3,rfl,coords4⟩ := uncons coords3
  have empty : t3=[] := by simpa [edges] using coords4
  subst t3
  have h1 := bal (indicator 1)
  have h2 := bal (indicator 2)
  have h3 := bal (indicator 3)
  have h7 := bal (indicator 7)
  norm_num [totalLoss,edges,edge,loss,gap,correction,largest,smallest,indicator] at h1 h2 h3 h7
  refine ⟨.four 0,?_⟩
  have eq0 : p0=1 := by omega
  have eq1 : p1=1 := by omega
  have eq2 : p2=1 := by omega
  have eq3 : p3=1 := by omega
  rw [eq0,eq1,eq2,eq3]
  rfl

private theorem nineShape_word {rs : List Band} {m : ℤ} {z : ℕ} (bal : balances rs m z)
    (shape : (edges rs,NestedKaprekarBands.midpoint m z)=nineShape) :
    ∃ ix, source m z rs=inputWord ix := by
  obtain ⟨coords0,center⟩ := Prod.mk.inj shape
  clear shape
  change edges rs=[(1,10),(2,9),(3,8),(5,7)] at coords0
  change NestedKaprekarBands.midpoint m z=some 5 at center
  have ne : z≠0 := fun eq => by simp [NestedKaprekarBands.midpoint,eq] at center
  have m5 : m=5 := by simpa [NestedKaprekarBands.midpoint,ne] using center
  subst m
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
  obtain ⟨p0,t0,rfl,coords1⟩ := uncons coords0
  obtain ⟨p1,t1,rfl,coords2⟩ := uncons coords1
  obtain ⟨p2,t2,rfl,coords3⟩ := uncons coords2
  obtain ⟨p3,t3,rfl,coords4⟩ := uncons coords3
  have empty : t3=[] := by simpa [edges] using coords4
  subst t3
  have h2 := bal (indicator 2)
  have h3 := bal (indicator 3)
  have h9 := bal (indicator 9)
  have h10 := bal (indicator 10)
  norm_num [totalLoss,edges,edge,loss,gap,correction,largest,smallest,indicator] at h2 h3 h9 h10
  refine ⟨.nine u,?_⟩
  have eq0 : p0=u+1 := by omega
  have eq1 : p1=u+1 := by omega
  have eq2 : p2=u+1 := by omega
  have eq3 : p3=u+1 := by omega
  rw [eq0,eq1,eq2,eq3]
  rfl

private theorem twoShape_word {rs : List Band} {m : ℤ} {z : ℕ} (bal : balances rs m z)
    (shape : (edges rs,NestedKaprekarBands.midpoint m z)=twoShape) :
    ∃ ix, source m z rs=inputWord ix := by
  obtain ⟨coords0,center⟩ := Prod.mk.inj shape
  clear shape
  change edges rs=[(3,7)] at coords0
  change NestedKaprekarBands.midpoint m z=none at center
  have zz : z=0 := by
    by_contra nz
    simp [NestedKaprekarBands.midpoint,nz] at center
  subst z
  obtain ⟨p0,t0,rfl,coords1⟩ := uncons coords0
  have empty : t0=[] := by simpa [edges] using coords1
  subst t0
  have h3 := bal (indicator 3)
  norm_num [totalLoss,edges,edge,loss,gap,correction,largest,smallest,indicator] at h3
  refine ⟨.two,?_⟩
  have eq0 : p0=1 := by omega
  rw [eq0]
  rfl

theorem parameters {rs : List Band} {m : ℤ} {z : ℕ} (bal : balances rs m z)
    (shape : (edges rs,NestedKaprekarBands.midpoint m z) ∈ exceptional) :
    ∃ i, source m z rs=inputWord i := by
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at shape
  rcases shape with h|h|h|h
  · exact fourLong_word bal h
  · exact fourShort_word bal h
  · exact nineShape_word bal h
  · exact twoShape_word bal h

end ElevenSpecialParameters
