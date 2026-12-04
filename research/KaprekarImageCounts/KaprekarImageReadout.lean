import KaprekarImageCodes

/-! Recover the multiplicities of folded bins from the lower half of a histogram. -/
namespace KaprekarImageReadout
open KaprekarHistograms KaprekarImageGaps KaprekarImageCodes

def read {b j : ℕ} (p : j<b) : Hist b →+ ℕ where
  toFun h := h ⟨j,p⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem read_u {b j : ℕ} (p : j<b) (k : ℕ) : read p (u b k)=if k=j then 1 else 0 := by
  simp [read,u,unit,digit]

def factor (b j : ℕ) := if 2*j=top b then 2 else 1

theorem read_pair {b j k : ℕ} (hb : 2≤b) (jr : j<rank b) (kr : k<rank b) :
    read (show j<b by unfold rank at *; omega) (pair b k) = if k=j then factor b j else 0 := by
  simp only [pair,map_add,read_u,factor]
  unfold rank top at *
  split_ifs <;> omega

theorem read_mass {b j : ℕ} (hb : 2≤b) (jr : j<rank b) (ps : Multiset ℕ) (ok : ∀ k∈ps, k<rank b) :
    read (show j<b by unfold rank at *; omega) (mass b ps)=factor b j*ps.count j := by
  induction ps using Multiset.induction_on with
  | empty => simp [mass]
  | cons k ps ih =>
    have klt := ok k (by simp)
    have rest := ih (fun p hp => ok p (by simp [hp]))
    have rep : mass b (k ::ₘ ps)=pair b k+mass b ps := by simp [mass]
    rw [rep]
    rw [map_add,read_pair hb jr klt,rest]
    by_cases e : k=j
    · subst k; simp [Nat.mul_add,add_comm]
    · simp [e,Ne.symm e]

theorem recover {b : ℕ} (hb : 2≤b) {ps qs : Multiset ℕ} (pp : ∀ j∈ps,j<rank b)
    (qp : ∀ j∈qs,j<rank b) {z t : ℕ}
    (eq : mass b ps+z • u b (top b)=mass b qs+t • u b (top b)) : ps=qs := by
  ext j
  by_cases h : j<rank b
  · have jb : j<b := by unfold rank at *; omega
    have neq : top b≠j := by unfold top rank at *; omega
    have e := congrArg (read jb) eq
    simp only [map_add,read_mass hb h _ pp,read_mass hb h _ qp,map_nsmul,read_u,if_neg neq,
      smul_zero,add_zero] at e
    exact Nat.eq_of_mul_eq_mul_left (by unfold factor; split <;> omega) e
  · have notP : j∉ps := fun p => h (pp j p)
    have notQ : j∉qs := fun p => h (qp j p)
    simp [Multiset.count_eq_zero.mpr notP,Multiset.count_eq_zero.mpr notQ]

def singleTokens (pad : Bool) (j : ℕ) : Multiset ℕ := if !pad && j==0 then 0 else {j}
def diagonal (b a : ℕ) (ps : Multiset ℕ) := (a-1) ::ₘ fold b a ::ₘ ps

theorem one_normal (b : ℕ) (pad : Bool) (w j : ℕ) :
    ∃ z : ℕ, value b pad w (.one j)=mass b (singleTokens pad j)+z • u b (top b) := by
  by_cases drop : (!pad && j==0)=true
  · refine ⟨w-2+1,?_⟩
    simp only [value,solo,drop,↓reduceIte,singleTokens,mass,Multiset.map_zero,Multiset.sum_zero,zero_add,add_nsmul,one_nsmul]
    ac_rfl
  · exact ⟨w-2,by simp [value,solo,singleTokens,drop,mass]⟩

theorem one_bounds {b j : ℕ} (pad : Bool) (jr : j<rank b) :
    ∀ k∈singleTokens pad j,k<rank b := by
  unfold singleTokens; split <;> simp_all

theorem tokens_injective (pad : Bool) : Function.Injective (singleTokens pad) := by
  intro j k eq
  cases pad with
  | false =>
    simp [singleTokens] at eq
    split_ifs at eq <;> simp_all
  | true => simpa [singleTokens] using eq

theorem diagonal_normal {b a : ℕ} (hb : 2≤b) (pa : 1≤a) (ah : a≤half b) (w : ℕ)
    (pad : Bool) (ps : Multiset ℕ) : ∃ z : ℕ,
    value b pad w (.many a a ps)=mass b (diagonal b a ps)+z • u b (top b) := by
  refine ⟨w-2*(ps.card+2),?_⟩
  have h : a≤top b := by unfold half top at *; omega
  have eq : top b-(a-1)=b-a := by unfold top; omega
  simp only [value,diagonal,mass,Multiset.map_cons,Multiset.sum_cons]
  rw [pair_fold h]
  simp only [marks,pair,eq,show b-(b-a)=a by omega]
  ac_rfl

theorem diagonal_bounds {b a : ℕ} (hb : 2≤b) (ap : 1≤a) (ah : a≤half b)
    {ps : Multiset ℕ} (range : ∀ j∈ps, lower a a≤j ∧ j<rank b) :
    ∀ j∈diagonal b a ps, a-1≤j ∧ j<rank b := by
  intro j hj
  rcases Multiset.mem_cons.mp hj with rfl|hj
  · unfold half rank at *; omega
  · rcases Multiset.mem_cons.mp hj with rfl|hj
    · unfold fold top half rank at *; omega
    · have h := range j hj; unfold lower at h; omega

theorem diagonal_injective {b a d : ℕ} (hb : 2≤b) (pa : 1≤a) (ah : a≤half b) (pd : 1≤d) (dh : d≤half b)
    {ps qs : Multiset ℕ} (pr : ∀ j∈ps, lower a a≤j ∧ j<rank b) (qr : ∀ j∈qs, lower d d≤j ∧ j<rank b)
    (eq : diagonal b a ps=diagonal b d qs) : a=d ∧ ps=qs := by
  have hp : a-1∈diagonal b a ps := Multiset.mem_cons_self ..
  have hq : d-1∈diagonal b d qs := Multiset.mem_cons_self ..
  have h1 := (diagonal_bounds hb pd dh qr _ (eq ▸ hp)).1
  have h2 := (diagonal_bounds hb pa ah pr _ (eq.symm ▸ hq)).1
  have ad : a=d := by omega
  subst d
  exact ⟨rfl,by simpa [diagonal] using eq⟩

end KaprekarImageReadout
