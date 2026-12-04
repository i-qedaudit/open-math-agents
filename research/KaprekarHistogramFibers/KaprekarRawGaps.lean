import KaprekarImageCodes

/-! Full positive gap lists before the middle labels are folded together. -/
namespace KaprekarRawGaps
open KaprekarImageCodes KaprekarImageGaps

def allowed (b w : ℕ) (g : List ℕ) :=
  g.Pairwise (·≥·) ∧ (∀ j∈g, 1≤j ∧ j<b) ∧ 2*g.length≤w

def rawOk (b w : ℕ) : Code → Prop
  | .flat => True
  | .one u => 1≤u ∧ u<b ∧ 2≤w
  | .many u v qs => 1≤v ∧ v≤u ∧ u<b ∧ (∀ p∈qs, v≤p ∧ p≤u) ∧ 2*(qs.card+2)≤w

def gaps : Code → List ℕ
  | .flat => []
  | .one u => [u]
  | .many u v qs => u::(qs.sort (·≥·)++[v])

def classify (b : ℕ) : Code → Code
  | .flat => .flat
  | .one u => .one (fold b (u-1))
  | .many u v qs => .many (label b u) (label b v) (qs.map (fold b))

theorem sort_eq_self {p : List ℕ} (h : p.Pairwise (·≥·)) : (p : Multiset ℕ).sort (·≥·)=p := by
  apply List.Perm.eq_of_pairwise' _ h
  · apply Multiset.coe_eq_coe.mp
    exact Multiset.sort_eq ..
  · apply Multiset.pairwise_sort

theorem gaps_injective : Function.Injective gaps := by
  intro x y e
  have lens := congrArg List.length e
  cases x <;> cases y <;> simp [gaps] at lens e ⊢
  case one.one => exact e
  case many.many u v ps a d qs =>
    obtain ⟨rfl,sorted,rfl⟩ := e
    exact ⟨rfl,rfl,by simpa using congrArg (fun l : List ℕ => (l : Multiset ℕ)) sorted⟩

theorem allowed_gaps {b w : ℕ} {c : Code} (valid : rawOk b w c) : allowed b w (gaps c) := by
  cases c with
  | flat => simp [allowed,gaps]
  | one u => simpa [rawOk,allowed,gaps,and_assoc] using valid
  | many u v qs =>
    obtain ⟨pv,vu,ub,range,cap⟩ := valid
    have rng : ∀ j∈qs.sort (·≥·), v≤j ∧ j≤u := fun j hj => range j ((Multiset.mem_sort (·≥·)).mp hj)
    refine ⟨List.pairwise_cons.mpr ⟨?_,List.pairwise_append.mpr ⟨Multiset.pairwise_sort ..,by simp,?_⟩⟩,?_,?_⟩
    · intro j hj; rcases List.mem_append.mp hj with hj|hj
      · exact (rng _ hj).2
      · exact List.mem_singleton.mp hj ▸ vu
    · intro p hp j hj; exact List.mem_singleton.mp hj ▸ (rng p hp).1
    · intro j hj; rcases List.mem_cons.mp hj with rfl|hj
      · omega
      · rcases List.mem_append.mp hj with hj|hj
        · have := rng j hj; omega
        · exact List.mem_singleton.mp hj ▸ ⟨pv,vu.trans_lt ub⟩
    · simpa [gaps,Nat.add_assoc] using cap

theorem of_allowed {b w : ℕ} {g : List ℕ} (ok : allowed b w g) :
    ∃ c, rawOk b w c ∧ gaps c=g := by
  obtain ⟨order,bounds,cap⟩ := ok
  cases g with
  | nil => exact ⟨.flat,trivial,rfl⟩
  | cons u t =>
    rcases List.eq_nil_or_concat' t with rfl|⟨p,v,rfl⟩
    · exact ⟨.one u, ⟨(bounds u (by simp)).1,(bounds u (by simp)).2,by simpa using cap⟩,rfl⟩
    · obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
      obtain ⟨ordered,_,endp⟩ := List.pairwise_append.mp tail
      have rng (j : ℕ) (hj : j∈p) : v≤j ∧ j≤u :=
        ⟨endp _ hj v (by simp),head _ (by simp [hj])⟩
      refine ⟨.many u v p,⟨(bounds v (by simp)).1,head v (by simp),(bounds u (by simp)).2,
        fun j hj => rng j hj,by simpa [Nat.add_assoc] using cap⟩,?_⟩
      simp only [gaps,sort_eq_self ordered]

theorem classify_ok {b w : ℕ} (hb : 2≤b) {c : Code} (valid : rawOk b w c) :
    admissible b w (classify b c) := by
  cases c with
  | flat => trivial
  | one u => exact ⟨valid.2.2,fold_small hb⟩
  | many u v qs =>
    obtain ⟨pv,vu,ub,range,cap⟩ := valid
    obtain ⟨a1,ah⟩ := label_bounds (pv.trans vu) ub
    obtain ⟨d1,dh⟩ := label_bounds pv (vu.trans_lt ub)
    refine ⟨a1,ah,d1,dh,?_,by simpa using cap⟩
    intro j hj; obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hj
    have h := range p hp
    unfold lower label fold rank top
    omega

end KaprekarRawGaps
