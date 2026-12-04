import PeriodicCoreFrame

/-! Integer representatives for transitions between ready framed cores at any outer multiplicity. -/
namespace FramedPeriodicNumber
open KaprekarDigits KaprekarWidth LiftCore LiftBags OddFixedFrame

theorem output {B s : ℕ} {x : Bag} (hb : 0<B) (hs : 0<s) (rd : ready B x) :
    KaprekarNatural.digits (B+1) (number B s x)=digitsWord B s x ∧
      hist B (number B s x)=outer B s (advance B x) := by
  let w := digitsWord B s x
  obtain ⟨perm,tail,last⟩ := subtraction (B:=(B:ℤ)) (by omega) hs rd.1 (asc_order x) rd.2
  change w=tail++[(B:ℤ)] at last
  have vw : valid ((B:ℤ)+1) w := fixed_valid (by omega) _
  have bound : ∀ d∈w.map Int.toNat, d<B+1 := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have := vw a ha
    omega
  have top : ∀ ne : w.map Int.toNat≠[], (w.map Int.toNat).getLast ne≠0 := by simp [last,hb.ne']
  have digits : KaprekarNatural.digits (B+1) (number B s x)=w := by
    change (((Nat.digits (B+1) (Nat.ofDigits (B+1) (w.map Int.toNat))).map fun d : ℕ => (d:ℤ)))=w
    rw [Nat.digits_ofDigits _ (by omega) _ bound top,List.map_map]
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left (fun d hd => Int.toNat_of_nonneg (vw d hd).1)
  refine ⟨digits,?_⟩
  change bag (KaprekarNatural.digits (B+1) (number B s x))=_
  rw [digits]
  have h := Multiset.coe_eq_coe.mpr perm
  change bag w=bag (frame B s (reduced B (asc x))) at h
  simpa only [outer,advance,frame,bag_append,bag_replicate] using h

theorem step_from {B s n : ℕ} {x : Bag} (hb : 0<B) (hs : 0<s) (rd : ready B x)
    (eq : hist B n=outer B s x) : step (B+1) n=number B s x := by
  let u := KaprekarNatural.digits (B+1) n
  let v := frame B s (asc x)
  have perm : u.Perm v := by
    apply Multiset.coe_eq_coe.mp
    change bag u=bag (frame B s (asc x))
    rw [frame,bag_append,bag_append,bag_replicate,bag_replicate,bag_asc]
    exact eq
  have ord := frame_order (B:=(B:ℤ)) (by omega) s rd.1 (asc_order x)
  have sortedU : sorted u=v :=
    ((List.perm_insertionSort _ u).trans perm).eq_of_pairwise' (List.pairwise_insertionSort ..) ord
  have sortedV : sorted v=v := ord.insertionSort_eq
  have fixedEq : fixed ((B:ℤ)+1) u=digitsWord B s x := by
    change fixed _ u=fixed _ v
    simp only [fixed,sortedU,sortedV,perm.length_eq]
  obtain ⟨_,tail,last⟩ := subtraction (B:=(B:ℤ)) (by omega) hs rd.1 (asc_order x) rd.2
  change digitsWord B s x=tail++[(B:ℤ)] at last
  apply digits_inj (B:=B)
  rw [KaprekarNatural.natural_step (by omega),(output hb hs rd).1]
  change trim (fixed ((B:ℤ)+1) u)=_
  rw [fixedEq,last]
  simp [trim,hb.ne']

end FramedPeriodicNumber
