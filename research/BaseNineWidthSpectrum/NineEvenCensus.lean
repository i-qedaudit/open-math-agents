import NineEvenCertificate
import NineEvenFrameKeys

/-! A bijection between regular periodic integers of even width through 68 and their catalogue keys. -/
namespace NineEvenCensus
open NineWidthCore NinePeriodicCensus NineCensusTable NineHomogeneousCore NineEvenCandidates NineEvenBounds
open OddFixedFrame PeriodicCoreFrame RegularCycleCore NineEvenFrameKeys

theorem classified {n : ℕ} (cy : RegularCycle 8 n) (ev : mass (row n)%2=0) (bound : mass (row n)≤66) :
    let r := divide 2 (row n)
    listed r=true ∧ mass r≤33 ∧ row n=dilate 2 r := by
  have p := NineEvenCertificate.even_coordinates cy ev bound
  have half := NineHalfCatalog.half_mass p
  exact ⟨NineHalfCatalog.catalogue cy bound p,by omega,(NineEvenDescent.recover p).symm⟩

theorem frame_iff {r : Row} {s : ℕ} (hs : 0<s) (ev : mass r%2=0) (bound : mass r≤66) :
    (∃ n : ℕ, RegularCycle 8 n ∧ hist 8 n=outer 8 s (decode r)) ↔
      ∃ t : Row, listed t=true ∧ r=dilate 2 t := by
  constructor
  · rintro ⟨n,cy,frame⟩
    have e := read_frame frame
    rw [←e] at ev bound ⊢
    obtain ⟨inside,_,eq⟩ := classified cy ev bound
    exact ⟨_,inside,eq⟩
  · rintro ⟨t,inside,rfl⟩
    rw [total] at bound
    exact (NineScaledRegular.listed_realization (by decide) hs (by omega) inside).exists

def small : Set ℕ := {n | RegularCycle 8 n ∧ Even (Nat.digits 9 n).length ∧ (Nat.digits 9 n).length≤68}
def key (n : ℕ) := ((hist 8 n).count 0,divide 2 (row n))
def selected (group : List Row) : Set ℕ := {n | n∈small ∧ (key n).2∈group}

private theorem unpack {n : ℕ} (h : n∈small) :
    (key n).2∈allRows ∧ mass (key n).2+(key n).1≤34 ∧ row n=dilate 2 (key n).2 := by
  obtain ⟨cy,ev,lim⟩ := h
  obtain ⟨inside,short,eq⟩ := classified cy (even_mass cy ev) (max_mass cy lim)
  have w := weight cy
  rw [eq,total] at w
  exact ⟨in_catalogue.mpr ⟨short,inside⟩,by dsimp [key]; omega,eq⟩

private theorem normal_frame {n : ℕ} (cy : RegularCycle 8 n) :
    hist 8 n=outer 8 ((hist 8 n).count 0) (decode (row n)) :=
  (form (by decide) cy).2.1.trans (congrArg _ (represents cy))

theorem bijection {group : List Row} (sub : group⊆allRows) :
    Set.BijOn key (selected group) (↑(keys group).toFinset : Set (ℕ × Row)) := by
  refine ⟨?_,?_,?_⟩
  · rintro n ⟨hn,mem⟩
    exact List.mem_toFinset.mpr (NineEvenFrameKeys.member.mpr ⟨mem,zero_pos hn.1,(unpack hn).2.1⟩)
  · rintro n ⟨hn,_⟩ m ⟨hm,_⟩ same
    have zeros : (hist 8 n).count 0=(hist 8 m).count 0 := congrArg Prod.fst same
    have h := congrArg (fun p : ℕ × Row => dilate 2 p.2) same
    have rowsEq := (unpack hn).2.2.trans (h.trans (unpack hm).2.2.symm)
    apply NineScaledRegular.periodic_unique hn.1 hm.1
    exact (normal_frame hn.1).trans (by rw [zeros,rowsEq]; exact (normal_frame hm.1).symm)
  · rintro ⟨s,r⟩ hp
    obtain ⟨mem,hs,lim⟩ := NineEvenFrameKeys.member.mp (List.mem_toFinset.mp hp)
    obtain ⟨bound,inside⟩ := in_catalogue.mp (sub mem)
    obtain ⟨n,cy,frame⟩ := (NineScaledRegular.listed_realization (q:=2) (by decide) hs bound inside).exists
    have count := frame_zeros frame
    have rowEq := read_frame frame
    have back : divide 2 (dilate 2 r)=r := by cases r; simp [divide,dilate,Nat.mul_comm]
    have k : key n=(s,r) := by rw [key,count,rowEq,back]
    have len := weight cy
    rw [count,rowEq,total] at len
    have bounded : n∈small := ⟨cy,⟨mass r+s,by omega⟩,by omega⟩
    exact ⟨n,⟨bounded,by simpa only [k] using mem⟩,k⟩

theorem count {group : List Row} (sub : group⊆allRows) (distinct : group.Nodup) :
    (selected group).ncard=(keys group).length := by
  rw [(bijection sub).ncard_eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup (unique_keys distinct)]

/-- Count all ordinary periodic members, and one designated member of each regular cycle. -/
theorem totals : small.ncard=821 ∧ (selected heads).ncard=178 := by
  have covered : small=selected allRows := by
    ext n
    exact ⟨fun h => ⟨h,(unpack h).1⟩,fun h => h.1⟩
  obtain ⟨d,e,p,q⟩ := NineEvenFrameKeys.totals
  exact ⟨(congrArg Set.ncard covered).trans ((count (fun _ h => h) d).trans p),
    (count heads_subset e).trans q⟩

end NineEvenCensus
