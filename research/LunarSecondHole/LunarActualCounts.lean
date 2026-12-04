import LunarEntries

/-! For every cofactor degree at least four, the rational coefficient counts actual divisor supports. -/
namespace LunarActualCounts
open LunarWords LunarTokens LunarCatalog LunarEnumeration LunarEntries LunarAlphabet LunarSupports
open LunarRenewal LunarKernels LunarLocalLimit Polynomial Finset
noncomputable section

theorem object_pos (single : Bool) {d n : ℕ} (hd : 3 ≤ d) {w : List ℕ} (hw : w∈objects single d n) :
    LunarWords.Positive w := by
  have base (t : List ℕ) (ht : t∈front single d n) : LunarWords.Positive t := by
    rw [front,List.mem_cons,mem_join] at ht
    rcases ht with rfl|⟨s,hs,u,hu,rfl⟩
    · simp [LunarWords.Positive]
    · obtain ⟨ts,_,good,rfl⟩ := (mem_bounded _ _ _).mp hu
      have h := (alphabet_iff single hd _).mp ((rest_iff single hd _).mp hs).1
      exact (length_bound (s::ts) (by
        rw [List.forall_mem_cons]
        exact ⟨h,fun y hy => (alphabet_iff single hd _).mp (good y hy)⟩)).2
  cases single with
  | true => exact base w hw
  | false =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact pos_cons.mpr ⟨by decide,base u hu⟩

theorem object_nodup (single : Bool) {d : ℕ} (hd : 3 ≤ d) (n : ℕ) : (objects single d n).Nodup := by
  have eq := start_split single hd
  have nd := alphabet_nodup single d
  rw [eq,List.nodup_append'] at nd
  have ok (t : List ℕ) (ht : t∈rest single d) :=
    (alphabet_iff single hd _).mp ((rest_iff single hd _).mp ht).1
  have frontND : (front single d n).Nodup :=
    List.nodup_cons.mpr ⟨nil_outside ok,join_nodup nd.2.1 (bounded_nodup single hd _) ok⟩
  cases single with
  | true => exact frontND
  | false => exact frontND.map (List.append_right_injective [1])

def actual (single : Bool) (d p : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((range (p+1)).powerset).filter (fun a => p∈a ∧ divides a (target (p+(d+1)) 2) ∧ headSize a=mode single)

def listing (single : Bool) (d p : ℕ) := ((objects single d p).filter (fun w => w.sum==p)).map anchors

theorem supports (single : Bool) {d : ℕ} (hd : 3 ≤ d) (p : ℕ) :
    (listing single d p).toFinset=actual single d p := by
  classical
  ext a
  simp only [listing,List.mem_toFinset,List.mem_map,List.mem_filter,beq_iff_eq,actual,mem_filter,mem_powerset]
  constructor
  · rintro ⟨w,⟨ok,sp⟩,rfl⟩
    have h := (object_iff single hd (object_pos single hd ok) sp.le).mp ok
    rw [sp] at h
    exact ⟨fun k hk => mem_range.mpr (by have := LunarWords.bounded w k hk; omega),sp ▸ last_mem w,h⟩
  · rintro ⟨small,last,div,mode'⟩
    have first := (divisor_endpoints (by decide : 0<2) div).1
    obtain ⟨w,pos,rfl,sp⟩ := represent a first last (fun i hi => by have h := mem_range.mp (small hi); omega)
    have h := (object_iff single hd pos sp.le).mpr ⟨by simpa only [sp] using div,mode'⟩
    exact ⟨w,⟨h,sp⟩,rfl⟩

theorem listing_nodup (single : Bool) {d : ℕ} (hd : 3 ≤ d) (p : ℕ) : (listing single d p).Nodup := by
  apply List.Nodup.map_on _ ((object_nodup single hd p).filter _)
  intro x hx y hy eq
  exact LunarWords.unique (object_pos single hd (List.mem_filter.mp hx).1) (object_pos single hd (List.mem_filter.mp hy).1) eq

theorem object_coefficient (single : Bool) {d : ℕ} (hd : 3 ≤ d) (p : ℕ) :
    (row (kind single) d).coeff p=(weights (objects single d p) Z).coeff p := by
  let k := kind single
  let t := T k d
  let a := alphabet single d
  let v := weights (LunarEnumeration.bounded a p) Z
  let h := weights (rest single d) Z
  have w : weights a Z=t := weight_formula single d Z
  have z : t.coeff 0=0 := zero_coeff k (by omega)
  have recu : kernel t=(v:Series)+(t:Series)^(p+1)*kernel t := by
    have c := complement a p (w ▸ z)
    change kernel (weights a Z)= (v:Series)+((weights a Z:Poly):Series)^(p+1)*kernel (weights a Z) at c
    rwa [w] at c
  have fix := identity t z
  have sp : t=weights (initials single) Z+h := by rw [← w]; unfold a; rw [start_split single hd]; simp [weights,h]
  have fr : weights (front single d p) Z=1+h*v := by
    change Z^([].sum)+weights (join (rest single d) (LunarEnumeration.bounded a p)) Z=_
    rw [weight_join]; simp [h,v]
  let lead := if single then h else Z*h
  have eq : row (kind single) d=((weights (objects single d p) Z:Poly):Series)+(t:Series)^(p+1)*((lead:Series)*kernel t) := by
    cases single with
    | true =>
      have iss : weights (initials true) Z=Z+Z^2 := by simp [initials,weights]
      rw [iss] at sp
      have split := congrArg (fun a : Poly => (a:Series)) sp
      simp only [Polynomial.coe_add,Polynomial.coe_pow] at split
      change (((1-Z-Z^2:Poly):Series))*kernel t=((weights (front true d p) Z:Poly):Series)+_
      rw [fr]
      simp only [lead,if_true,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_mul]
      linear_combination fix+(h:Series)*recu+kernel t*split
    | false =>
      have iss : weights (initials false) Z=Z := by simp [initials,weights]
      rw [iss] at sp
      have split := congrArg (fun a : Poly => (a:Series)) sp
      simp only [Polynomial.coe_add] at split
      change (((Z*(1-Z):Poly):Series))*kernel t=((weights ((front false d p).map ([1]++·)) Z:Poly):Series)+_
      rw [weight_prefix,fr]
      simp only [lead,Bool.false_eq_true,if_false,List.sum_cons,List.sum_nil,Nat.add_zero,pow_one,
        Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_add]
      linear_combination (Z:Series)*fix+(Z:Series)*(h:Series)*recu+(Z:Series)*kernel t*split
  have c := congrArg (fun f : Series => f.coeff p) eq
  simpa only [map_add,high z,Polynomial.coeff_coe,add_zero] using c

theorem count_divisors (single : Bool) {d : ℕ} (hd : 3 ≤ d) (p : ℕ) :
    (row (kind single) d).coeff p=((actual single d p).card:ℝ)*delta p := by
  rw [object_coefficient single hd,weight_count,← supports single hd,
    List.toFinset_card_of_nodup (listing_nodup single hd p),listing,List.length_map]

end
end LunarActualCounts
