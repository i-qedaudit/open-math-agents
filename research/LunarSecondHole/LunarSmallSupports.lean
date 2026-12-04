import LunarActualCounts
import LunarShortRows

/-! A geometric bound for all actual divisor supports of small cofactor degree. -/
namespace LunarSmallSupports
open LunarWords LunarScan LunarGaps LunarSupports LunarAlphabet LunarEnumeration LunarActualCounts
open LunarRenewal LunarKernels LunarLocalLimit LunarFinite LunarShortRows Finset
noncomputable section

def bucket (s : Bool) (m p : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((range (p+1)).powerset).filter (fun a => p∈a ∧ divides a (target (p+m) 2) ∧ headSize a=mode s)

theorem bucket_spec (s : Bool) (m p : ℕ) (a : Finset ℕ) :
    a∈bucket s m p ↔ (∀ i∈a,i≤p) ∧ p∈a ∧ divides a (target (p+m) 2) ∧ headSize a=mode s := by
  classical
  simp only [bucket,mem_filter,mem_powerset,Finset.subset_iff,mem_range,Nat.lt_succ_iff]

theorem gap_cap {p m i j : ℕ} {a : Finset ℕ} (h : divides a (target (p+m) 2))
    (last : p∈a) (bound : ∀ t∈a,t≤p) (adj : Adjacent a i j) : j ≤ i+(m+3) := by
  obtain ⟨b,eq⟩ := h
  by_contra! bad
  have hit : i+(m+3)∈sumset a b := by
    rw [eq]
    exact mem_target.mpr ⟨by have := bound _ adj.2.1; omega,by omega⟩
  obtain ⟨x,hx,y,hy,xy⟩ := mem_sumset.mp hit
  have py : p+y∈target (p+m) 2 := eq ▸ mem_sumset.mpr ⟨p,last,y,hy,rfl⟩
  have le := (mem_target.mp py).1
  have gt : i<x := by omega
  have := adj.2.2.2 _ hx gt
  omega

theorem gaps_in_word {v : List ℕ} {M : ℕ} (pv : LunarWords.Positive v)
    (cap : ∀ i j,Adjacent (anchors v) i j → j ≤ i+M) : ∀ g∈v,g≤M := by
  induction v with
  | nil => simp
  | cons g v ih =>
    obtain ⟨pg,pt⟩ := pos_cons.mp pv
    rw [List.forall_mem_cons]
    refine ⟨by simpa using cap 0 g (adj_first pg v),ih pt ?_⟩
    intro i j a
    have le := cap (g+i) (g+j) ((adj_shift pg v).mpr a)
    omega

def digits : List (List ℕ) := [[1],[2],[3],[4],[5],[6],[7],[8],[9],[10]]

theorem digit_mem {g : ℕ} (p : 0<g) (b : g≤10) : [g]∈digits := by interval_cases g <;> decide

theorem digit_weight : weights digits Z=T .full 8 := by
  norm_num [digits,weights,T,steps,extra,sum_range_succ]
  ring

theorem bounded_words {v : List ℕ} (pv : LunarWords.Positive v) (bound : ∀ g∈v,g≤10) :
    v∈LunarEnumeration.bounded digits v.sum := by
  apply (mem_bounded _ _ _).mpr
  use v.map (fun g => [g])
  have cap : v.length ≤ v.sum := by
    clear bound
    induction v with
    | nil => simp
    | cons g v ih =>
      obtain ⟨pg,pt⟩ := pos_cons.mp pv
      have h := ih pt
      simp only [List.length_cons,List.sum_cons]
      omega
  exact ⟨by simpa using cap,fun t ht => by obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht; exact digit_mem (pv g hg) (bound g hg),List.flatMap_singleton' v⟩

def normalized (s : Bool) (m p : ℕ) : ℝ := (bucket s m p).card*delta p

theorem small_bound (s : Bool) {m : ℕ} (hm : m<8) (p : ℕ) :
    normalized s m p ≤ (row .full 8).coeff p := by
  let l := ((LunarEnumeration.bounded digits p).filter (fun w => w.sum==p)).map anchors
  have sub : bucket s m p ⊆ l.toFinset := by
    intro a ha
    obtain ⟨bound,last,div,_⟩ := (bucket_spec s m p a).mp ha
    obtain ⟨v,pv,rfl,sv⟩ := represent a (divisor_endpoints (by decide : 0<2) div).1 last bound
    have gaps := gaps_in_word (M:=m+3) pv (fun i j adj => gap_cap div last bound adj)
    have mem := bounded_words pv (fun g hg => by have := gaps g hg; omega)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨sv ▸ mem,beq_iff_eq.mpr sv⟩,rfl⟩)
  have num := (card_le_card sub).trans l.toFinset_card_le
  have w0 : (weights digits Z).coeff 0=0 := digit_weight ▸ zero_coeff .full (by decide : 0<8)
  have h := bounded_count digits p w0
  rw [digit_weight] at h
  simp only [row,J,entry,Polynomial.coe_one,one_mul,h]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (bucket s m p).card ≤ _ by simpa [l] using num)) (delta_pos _).le

theorem small_geo (s : Bool) {m : ℕ} (hm : m<8) : Geometric (normalized s m) := by
  obtain ⟨B,r,hB,pr,rr,h⟩ := regular_geo .full (d:=8) (by decide)
  refine ⟨B,r,hB,pr,rr,fun p => ?_⟩
  rw [abs_of_nonneg (show 0≤normalized s m p by unfold normalized; positivity [delta_pos p])]
  exact ((small_bound s hm p).trans (le_abs_self _)).trans (h p)

end
end LunarSmallSupports
