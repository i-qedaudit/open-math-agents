import NineFixedCore
import FixedTransport

/-! Ordinary digit histograms with c or more copies of every interior label. -/
namespace OddFixedFrame
open KaprekarDigits KaprekarWidth LiftCore LiftBags LiftFamily FixedTransport

abbrev hist (B n : ℕ) := bag (KaprekarNatural.digits (B+1) n)
def outer (B s : ℕ) (x : Bag) : Bag := s • {0}+x+s • {(B:ℤ)}
def digitsWord (B s : ℕ) (x : Bag) := fixed ((B:ℤ)+1) (frame B s (asc x))
def number (B s : ℕ) (x : Bag) := Nat.ofDigits (B+1) ((digitsWord B s x).map Int.toNat)

/-- s zeros, s+c maxima, and at least c copies of every intervening digit. -/
def countsAtLeast (B s c n : ℕ) := (hist B n).count 0=s ∧ (hist B n).count (B:ℤ)=s+c ∧
  ∀ j : ℤ, 1 ≤ j → j<(B:ℤ) → c ≤ (hist B n).count j

theorem full_count (B : ℕ) (d : ℤ) : (full B).count d = if 1 ≤ d ∧ d ≤ B then 1 else 0 := by
  have mem : d∈full B ↔ 1 ≤ d ∧ d ≤ B := by change d∈labels 1 B ↔ _; rw [labels_mem]; omega
  by_cases yes : 1 ≤ d ∧ d ≤ B
  · rw [if_pos yes]
    exact Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr ((labels_order 1 B).imp ne_of_lt)) (mem.mpr yes)
  · rw [if_neg yes]
    exact Multiset.count_eq_zero_of_notMem (fun h => yes (mem.mp h))

theorem bounded_core {B c : ℕ} {e : Bag} (loc : inside B e) : bounded B (asc (c • full B+e)) := by
  intro j hj
  rcases Multiset.mem_add.mp ((Multiset.mem_sort _).mp hj) with h|h
  · have b := labels_mem.mp (Multiset.mem_nsmul.mp h).2
    omega
  · exact ⟨(loc j h).1,(loc j h).2.le⟩

private theorem outer_count (B s c : ℕ) (j : ℤ) :
    (outer B s (c • full B)).count j =
      (if j=0 then s else 0)+(if 1 ≤ j ∧ j ≤ B then c else 0)+(if j=B then s else 0) := by
  simp only [outer,Multiset.count_add,Multiset.count_nsmul,full_count,Multiset.count_singleton]
  split_ifs <;> simp

theorem extract {B s c n : ℕ} (hb : 0<B) (input : countsAtLeast B s c n) :
    ∃ e : Bag, inside B e ∧ hist B n=outer B s (c • full B+e) := by
  let u := hist B n
  let k := outer B s (c • full B)
  let e := u-k
  have le : k ≤ u := by
    apply Multiset.le_iff_count.mpr
    intro j
    change (outer B s (c • full B)).count j ≤ (hist B n).count j
    rw [outer_count]
    by_cases z : j=0
    · subst j; rw [input.1]; split_ifs <;> omega
    · by_cases high : j=B
      · subst j; rw [input.2.1]; split_ifs <;> omega
      · by_cases valid : 1 ≤ j ∧ j ≤ B
        · have h := input.2.2 j valid.1 (by omega)
          simpa [z,high,valid] using h
        · simp [z,high,valid]
  have transfer : e+k=u := tsub_add_cancel_of_le le
  refine ⟨e,?_,?_⟩
  · intro d hd
    have pos := Multiset.count_pos.mpr hd
    change 0 < (u-k).count d at pos
    rw [Multiset.count_sub, Nat.sub_pos_iff_lt] at pos
    have origin : d∈KaprekarNatural.digits (B+1) n := Multiset.count_pos.mp (by omega : 0 < u.count d)
    have b := KaprekarNatural.valid_digits (b:=B+1) (by omega) n d origin
    change (outer B s (c • full B)).count d < (hist B n).count d at pos
    rw [outer_count] at pos
    have zero : d≠0 := by
      rintro rfl
      rw [input.1] at pos
      split_ifs at pos <;> omega
    have high : d≠(B:ℤ) := by
      rintro rfl
      rw [input.2.1] at pos
      split_ifs at pos <;> omega
    omega
  · change u=_
    rw [←transfer]
    dsimp only [k,outer]
    ac_rfl

theorem counts_of_frame {B s c n : ℕ} (hb : 0<B) {e : Bag} (loc : inside B e)
    (eq : hist B n=outer B s (c • full B+e)) : countsAtLeast B s c n := by
  have form : hist B n=outer B s (c • full B)+e := by rw [eq]; unfold outer; ac_rfl
  have noZero : (0:ℤ)∉e := fun h => (show ¬(1:ℤ)≤0 by decide) (loc 0 h).1
  have noTop : (B:ℤ)∉e := fun h => lt_irrefl _ (loc _ h).2
  unfold countsAtLeast
  simp only [form,Multiset.count_add,outer_count,Multiset.count_eq_zero_of_notMem noZero,Multiset.count_eq_zero_of_notMem noTop]
  refine ⟨?_,?_,?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro j jl jh
    split_ifs <;> omega

theorem digits_inj {B n m : ℕ} (eq : KaprekarNatural.digits (B+1) n=KaprekarNatural.digits (B+1) m) : n=m := by
  have e := congrArg (List.map Int.toNat) eq
  simpa [KaprekarNatural.digits,List.map_map,Function.comp_def] using e

theorem realize {B s : ℕ} {x : Bag} (hb : 0<B) (hs : 0<s) (hx : ready B x) (fix : advance B x=x) :
    KaprekarNatural.digits (B+1) (number B s x)=digitsWord B s x ∧
      hist B (number B s x)=outer B s x ∧ step (B+1) (number B s x)=number B s x := by
  let v := frame B s (asc x)
  let w := digitsWord B s x
  have ord := frame_order (B:=(B:ℤ)) (by omega) s hx.1 (asc_order x)
  obtain ⟨perm,tail,last⟩ := subtraction (B:=(B:ℤ)) (by omega) hs hx.1 (asc_order x) hx.2
  change w=tail++[(B:ℤ)] at last
  have vw : valid ((B:ℤ)+1) w := fixed_valid (by omega) v
  have bound : ∀ d∈w.map Int.toNat, d<B+1 := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have := vw a ha
    omega
  have top : ∀ ne : w.map Int.toNat≠[], (w.map Int.toNat).getLast ne≠0 := by simp [last,hb.ne']
  have dw : KaprekarNatural.digits (B+1) (number B s x)=w := by
    change (((Nat.digits (B+1) (Nat.ofDigits (B+1) (w.map Int.toNat))).map fun d : ℕ => (d:ℤ)))=w
    rw [Nat.digits_ofDigits _ (by omega) _ bound top,List.map_map]
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left (fun d hd => Int.toNat_of_nonneg (vw d hd).1)
  have corePerm : (reduced B (asc x)).Perm (asc x) := Multiset.coe_eq_coe.mp (fix.trans (bag_asc x).symm)
  have p : w.Perm v := perm.trans ((corePerm.append_left _).append_right _)
  have sortedW : sorted w=v := ((List.perm_insertionSort _ w).trans p).eq_of_pairwise' (List.pairwise_insertionSort ..) ord
  have sortedV : sorted v=v := ord.insertionSort_eq
  refine ⟨dw,?_,?_⟩
  · have hh := Multiset.coe_eq_coe.mpr p
    change bag w=bag (frame B s (asc x)) at hh
    rw [frame,bag_append,bag_append,bag_replicate,bag_replicate,bag_asc] at hh
    change bag (KaprekarNatural.digits (B+1) (number B s x))=_
    rwa [dw]
  · apply digits_inj (B:=B)
    rw [KaprekarNatural.natural_step (by omega),dw,ordinary]
    push_cast
    have eq : fixed ((B:ℤ)+1) w=w := by
      change fixed ((B:ℤ)+1) w=fixed ((B:ℤ)+1) v
      simp only [fixed,sortedW,sortedV,p.length_eq]
    rw [eq,last]
    simp [trim,hb.ne']

end OddFixedFrame
