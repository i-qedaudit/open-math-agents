import LunarSmallSupports
import LunarTheorem

/-! The dyadic asymptotic law for the cardinality of the actual set of additive divisors. -/
namespace LunarDivisorLimit
open LunarSmallSupports LunarActualCounts LunarSupports LunarAlphabet LunarKernels LunarRenewal
open LunarTheorem LunarFamilies LunarProfile LunarLocalLimit LunarFinite LunarDyadic Finset Filter
open scoped Topology
noncomputable section

def number (s : Bool) (n : ℕ) := ∑ m∈range n,(bucket s m (n-(m+1))).card
def classes (s : Bool) (n : ℕ) := (range n).biUnion (fun m => bucket s m (n-(m+1)))
def divisors (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (range n).powerset.filter (fun a => divides a (target (n-1) 2))

theorem mem_classes {s : Bool} {n : ℕ} (hn : 0<n) (a : Finset ℕ) :
    a∈classes s n ↔ a ⊆ range n ∧ divides a (target (n-1) 2) ∧ headSize a=mode s := by
  rw [classes,mem_biUnion]
  constructor
  · rintro ⟨m,hm,ha⟩
    have h := mem_range.mp hm
    obtain ⟨upper,_,dv,e⟩ := (bucket_spec _ _ _ _).mp ha
    rw [show n-(m+1)+m=n-1 by omega] at dv
    exact ⟨fun i hi => mem_range.mpr (by have := upper i hi; omega),dv,e⟩
  · rintro ⟨sub,dv,e⟩
    have z := (divisor_endpoints (by decide : 0<2) dv).1
    let p := a.max' ⟨0,z⟩
    have pm : p∈a := a.max'_mem _
    have pl := mem_range.mp (sub pm)
    let m := n-1-p
    have mp : n-(m+1)=p := by dsimp [m]; omega
    use m,mem_range.mpr (by dsimp [m]; omega)
    rw [mp]
    exact (bucket_spec _ _ _ _).mpr ⟨fun i hi => a.le_max' i hi,pm,by simpa only [show p+m=n-1 by dsimp [m]; omega] using dv,e⟩

theorem class_card (s : Bool) (n : ℕ) : (classes s n).card=number s n := by
  unfold classes number
  apply card_biUnion
  intro i hi j hj neq
  apply Finset.disjoint_left.mpr
  intro a ai aj
  obtain ⟨bi,pi,_,_⟩ := (bucket_spec _ _ _ _).mp ai
  obtain ⟨bj,pj,_,_⟩ := (bucket_spec _ _ _ _).mp aj
  have e := (bi _ pj).antisymm (bj _ pi)
  have h := mem_range.mp hi
  have k := mem_range.mp hj
  omega

theorem partition {n : ℕ} (hn : 0<n) : (divisors n).card=number true n+number false n := by
  classical
  have eq : divisors n=classes true n ∪ classes false n := by
    ext a
    simp only [divisors,mem_filter,mem_powerset,mem_union,mem_classes hn]
    have either : headSize a=mode true ∨ headSize a=mode false := by
      simp only [mode,if_true,Bool.false_eq_true,if_false]
      have := head_bound a
      omega
    tauto
  have dis : Disjoint (classes true n) (classes false n) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have h := ((mem_classes hn a).mp ha).2.2
    have k := ((mem_classes hn a).mp hb).2.2
    simp_all [mode]
  rw [eq,card_union_of_disjoint dis,class_card,class_card]

theorem large_value (s : Bool) {m : ℕ} (hm : 8 ≤ m) (p : ℕ) :
    normalized s m p=(row (kind s) (m-1)).coeff p := by
  obtain ⟨d,rfl⟩ : ∃ d,m=d+1 := ⟨m-1,by omega⟩
  exact (count_divisors s (d:=d) (by omega) p).symm

theorem class_limit (s : Bool) {u : ℕ} (hu : 0<u) :
    Tendsto (fun j : ℕ => scale (u*2^j)*(number s (u*2^j):ℝ)) atTop (𝓝 (limitValue (kind s) u)) := by
  let early (n : ℕ) := ∑ m∈range 8,(n:ℝ)*delta (m+1)*normalized s m (n-(m+1))
  have small : Tendsto early atTop (𝓝 0) := by
    have h := tendsto_finsetSum (range 8) (fun m hm => finite_vanish (small_geo s (mem_range.mp hm)) (m+1))
    simpa only [sum_const_zero] using h
  have base := (tail_limit (kind s) hu).add (small.comp (length_tendsto hu))
  rw [add_zero] at base
  apply base.congr' _
  filter_upwards [(length_tendsto hu).eventually_ge_atTop 8] with j h
  let n := u*2^j
  have eq := split_total (kind s) (normalized s) h
  change total (family (kind s)) n+early n=scale n*(number s n:ℝ)
  rw [← eq]
  congr 1
  simp only [number,Nat.cast_sum]
  apply sum_congr rfl
  intro m _
  let p := n-(m+1)
  change (2:ℝ)^p*(if m<8 then normalized s m p else (row (kind s) (m-1)).coeff p)=(bucket s m p).card
  have pick : (if m<8 then normalized s m p else (row (kind s) (m-1)).coeff p)=normalized s m p := by
    split
    · rfl
    · exact (large_value s (by omega) p).symm
  rw [pick,normalized,delta,one_div,inv_pow]
  field_simp

theorem dyadic_divisors {u : ℕ} (hu : 0<u) :
    Tendsto (fun j : ℕ => scale (u*2^j)*((divisors (u*2^j)).card:ℝ)) atTop
      (𝓝 (profile (11*u)/11+profile (21*u)/21)) := by
  have h := (class_limit true hu).add (class_limit false hu)
  apply h.congr
  intro j
  rw [partition (by positivity : 0<u*2^j),Nat.cast_add,mul_add]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem absolute_certificates :
    LunarIntervals.upper 11/11+LunarIntervals.upper 21/21 < 199853/1000000 ∧
    199853/1000000 < LunarIntervals.lower 33/11+LunarIntervals.lower 63/21 := by decide +kernel

theorem normalized_divisors_diverge :
    ¬∃ c, Tendsto (fun n : ℕ => scale n*((divisors n).card:ℝ)) atTop (𝓝 c) := by
  have h1 := dyadic_divisors (u:=1) (by decide)
  have h3 := dyadic_divisors (u:=3) (by decide)
  norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul,mul_one,show (11:ℝ)*3=33 by norm_num,show (21:ℝ)*3=63 by norm_num] at h1 h3
  apply LunarSeparation.no_limit _ h1 h3
  have lo : (LunarIntervals.upper 11:ℝ)/11+LunarIntervals.upper 21/21 < 199853/1000000 :=
    by simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr absolute_certificates.1
  have hi : (199853/1000000:ℝ) < (LunarIntervals.lower 33:ℝ)/11+LunarIntervals.lower 63/21 :=
    by simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr absolute_certificates.2
  have a := (LunarIntervals.enclosure (q:=11) (by decide)).2
  have b := (LunarIntervals.enclosure (q:=21) (by decide)).2
  have c := (LunarIntervals.enclosure (q:=33) (by decide)).1
  have d := (LunarIntervals.enclosure (q:=63) (by decide)).1
  norm_num only [Nat.cast_ofNat] at a b c d
  exact ne_of_lt (by linarith)

end
end LunarDivisorLimit
