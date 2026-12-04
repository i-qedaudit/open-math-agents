import Mathlib

/-! An exact product formula for fibers of a multiset map on a finite alphabet. -/
namespace MultisetMapFibers

private theorem sym_card (s : Finset ℕ) (n : ℕ) :
    (s.sym n).card=(s.card+n-1).choose n := by
  let e : s ↪ ℕ := Function.Embedding.subtype _
  have u : (Finset.univ : Finset s).map e=s := by ext j; simp [e]
  have eq := congrArg Finset.card (Finset.sym_map (n:=n) e (Finset.univ : Finset s))
  rw [u,Finset.card_map,Finset.sym_univ,Finset.card_univ,Sym.card_sym_eq_choose,Fintype.card_coe] at eq
  exact eq

private def piece (s : Finset ℕ) (f : ℕ → ℕ) (j n : ℕ) : Finset (Multiset ℕ) :=
  (((s.filter fun x => f x=j).sym n).map ⟨fun x => x.val,Subtype.val_injective⟩)

private theorem mem_piece {s : Finset ℕ} {f : ℕ → ℕ} {j n : ℕ} {p : Multiset ℕ} :
    p∈piece s f j n ↔ p.card=n ∧ ∀ x∈p,x∈s ∧ f x=j := by
  rw [piece,Finset.mem_map]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t.2,fun x hx => Finset.mem_filter.mp (Finset.mem_sym_iff.mp ht x hx)⟩
  · rintro ⟨cap,h⟩
    exact ⟨⟨p,cap⟩, Finset.mem_sym_iff.mpr (fun x hx => Finset.mem_filter.mpr (h x hx)),rfl⟩

def table (s : Finset ℕ) (f : ℕ → ℕ) (p : Multiset ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | j+1 => ((table s f p j) ×ˢ piece s f j (p.count j)).image (fun q => q.1+q.2)

private theorem filter_step (p : Multiset ℕ) (j : ℕ) :
    p.filter (·<j+1) = p.filter (·<j)+Multiset.replicate (p.count j) j := by
  ext x
  simp only [Multiset.count_filter,Multiset.count_add,Multiset.count_replicate]
  split_ifs <;> subst_vars <;> simp_all <;> omega

private theorem split_map (s : Finset ℕ) (f : ℕ → ℕ) (p : Multiset ℕ) (j : ℕ) {q : Multiset ℕ}
    (ok : ∀ x∈q,x∈s) (eq : q.map f=p.filter (·<j+1)) :
    ∃ l t, (∀ x∈l,x∈s) ∧ l.map f=p.filter (·<j) ∧
      t∈piece s f j (p.count j) ∧ l+t=q := by
  let t := q.filter (fun x => f x=j)
  let l := q.filter (fun x => f x≠j)
  have bounds {x : ℕ} (hx : x∈q) : f x<j+1 := by
    have hx' := Multiset.mem_map_of_mem f hx
    rw [eq] at hx'
    exact (Multiset.mem_filter.mp hx').2
  have proj : l.map f = (p.filter (·<j+1)).filter (·≠j) := by
    rw [← eq,Multiset.filter_map]; rfl
  have proj' : t.map f = (p.filter (·<j+1)).filter (·=j) := by
    rw [← eq,Multiset.filter_map]; rfl
  have len := congrArg Multiset.card proj'
  rw [Multiset.filter_eq',Multiset.card_replicate,Multiset.card_map,Multiset.count_filter,
    if_pos (Nat.lt_succ_self _)] at len
  refine ⟨l,t,fun x hx => ok _ (Multiset.mem_filter.mp hx).1,?_,mem_piece.mpr ⟨len,?_⟩,?_⟩
  · rw [proj]; ext x
    simp only [Multiset.count_filter]; split_ifs <;> omega
  · intro x hx
    obtain ⟨h,e⟩ := Multiset.mem_filter.mp hx
    exact ⟨ok _ h,e⟩
  · exact (add_comm l t).trans (Multiset.filter_add_not _ _)

theorem mem_table (s : Finset ℕ) (f : ℕ → ℕ) (p : Multiset ℕ) (n : ℕ) (q : Multiset ℕ) :
    q∈table s f p n ↔ (∀ x∈q,x∈s) ∧ q.map f=p.filter (·<n) := by
  induction n generalizing q with
  | zero => simp [table]; aesop
  | succ j ih =>
    rw [table,Finset.mem_image]
    constructor
    · rintro ⟨⟨l,t⟩,pair,rfl⟩
      obtain ⟨hl,ht⟩ := Finset.mem_product.mp pair
      obtain ⟨support,mapl⟩ := (ih _).mp hl
      obtain ⟨len,h⟩ := mem_piece.mp ht
      refine ⟨fun x hx => (Multiset.mem_add.mp hx).elim (support x) (fun mem => (h _ mem).1),?_⟩
      have eqt : t.map f=Multiset.replicate (p.count j) j := by
        apply Multiset.eq_replicate.mpr
        exact ⟨by simpa using len,fun x hx => by obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp hx; exact (h _ hk).2⟩
      rw [Multiset.map_add,mapl,eqt,filter_step]
    · rintro ⟨bound,eq⟩
      obtain ⟨l,t,hl,el,ht,join⟩ := split_map s f p j bound eq
      exact ⟨(l,t),Finset.mem_product.mpr ⟨(ih _).mpr ⟨hl,el⟩,ht⟩,join⟩

theorem card_table (s : Finset ℕ) (f : ℕ → ℕ) (p : Multiset ℕ) (n : ℕ) :
    (table s f p n).card=∏ j∈Finset.range n, ((s.filter (fun x => f x=j)).card+p.count j-1).choose (p.count j) := by
  induction n with
  | zero => simp [table]
  | succ j ih =>
    rw [table,Finset.card_image_of_injOn,Finset.card_product,ih,piece,Finset.card_map,sym_card,Finset.prod_range_succ]
    intro x hx y hy eq
    have extract_part (v : Multiset ℕ × Multiset ℕ)
        (h : v∈table s f p j ×ˢ piece s f j (p.count j)) :
        (v.1+v.2).filter (fun k => f k=j)=v.2 := by
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp h
      have le := ((mem_table _ _ _ _ _).mp hl).2
      have zero : v.1.filter (fun k => f k=j)=0 := by
        apply Multiset.filter_eq_nil.mpr
        intro k hk
        have mapped := Multiset.mem_map_of_mem f hk
        rw [le] at mapped
        exact Nat.ne_of_lt (Multiset.mem_filter.mp mapped).2
      have full : v.2.filter (fun k => f k=j)=v.2 :=
        Multiset.filter_eq_self.mpr (fun k hk => (mem_piece.mp hr).2 k hk |>.2)
      rw [Multiset.filter_add,zero,full,zero_add]
    have right := (extract_part x hx).symm.trans ((congrArg (Multiset.filter (fun k => f k=j)) eq).trans (extract_part y hy))
    exact Prod.ext (add_right_cancel (by simpa only [right] using eq)) right

end MultisetMapFibers
