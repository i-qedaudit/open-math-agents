import LunarScan

/-! The positive gap words for cofactor degrees at least four have a unique tokenization. -/
namespace LunarTokens
open LunarWords LunarScan LunarGaps LunarRules LunarSupports

def suffix (e m g : ℕ) (s : List ℕ) :=
  (e=1 ∧ (s=[1] ∨ s=[2])) ∨ (e=0 ∧ ((g+1=m ∧ s=[2]) ∨ s=[1,1]))

def token (e m : ℕ) (v : List ℕ) :=
  (∃ g, 0<g ∧ g+2 ≤ m ∧ v=[g]) ∨
    ∃ g s, 0<g ∧ m<g+2 ∧ g ≤ m+1 ∧ suffix e m g s ∧ v=g::s

def code (e m : ℕ) (v : List ℕ) :=
  ∃ ts : List (List ℕ), (∀ s∈ts,token e m s) ∧ ts.flatten=v

theorem edge_short {m g : ℕ} (short : g+2 ≤ m) (e : ℕ) (v : List ℕ) : edge e m g v := by
  unfold edge
  exact ⟨by omega,by omega,by omega⟩

theorem edge_long {m e g : ℕ} (ee : e≤1) (long : m<g+2) (cap : g ≤ m+1) {v : List ℕ} (p : Positive v) :
    edge e m g v ↔ ∃ s t, suffix e m g s ∧ v=s++t := by
  let a := ∃ t,v=1::t
  let b := ∃ t,v=2::t
  let c := ∃ t,v=1::1::t
  have dis : ¬(a ∧ b) := by rintro ⟨⟨t,h⟩,⟨u,k⟩⟩; simp [h] at k
  have ca : c → a := by rintro ⟨t,h⟩; exact ⟨1::t,h⟩
  have form : (∃ s t, suffix e m g s ∧ v=s++t) ↔
      (e=1 ∧ (a ∨ b)) ∨ (e=0 ∧ ((g+1=m ∧ b) ∨ c)) := by
    constructor
    · rintro ⟨s,t,(⟨one,rfl|rfl⟩|⟨zero,⟨eq,rfl⟩|rfl⟩),rfl⟩
      · exact Or.inl ⟨one,Or.inl ⟨t,rfl⟩⟩
      · exact Or.inl ⟨one,Or.inr ⟨t,rfl⟩⟩
      · exact Or.inr ⟨zero,Or.inl ⟨eq,t,rfl⟩⟩
      · exact Or.inr ⟨zero,Or.inr ⟨t,rfl⟩⟩
    · rintro (⟨one,⟨t,h⟩|⟨t,h⟩⟩|⟨zero,⟨eq,t,h⟩|⟨t,h⟩⟩)
      · exact ⟨[1],t,Or.inl ⟨one,Or.inl rfl⟩,h⟩
      · exact ⟨[2],t,Or.inl ⟨one,Or.inr rfl⟩,h⟩
      · exact ⟨[2],t,Or.inr ⟨zero,Or.inl ⟨eq,rfl⟩⟩,h⟩
      · exact ⟨[1,1],t,Or.inr ⟨zero,Or.inr rfl⟩,h⟩
  rw [form,edge,two_iff p,one_iff p]
  change (g ≤ m+1 ∧ (m<g+2 → (b ∨ c) ∨ (e=1 ∧ a)) ∧ (e=0 → m<g+1 → a)) ↔ _
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;>
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp_all
  all_goals omega

theorem drop (e m : ℕ) (s t : List ℕ) (ok : accepts e m (s++t)) : accepts e m t := by
  induction s with
  | nil => exact ok
  | cons g s ih => exact ih ok.2

theorem positive_drop {s t : List ℕ} (p : Positive (s++t)) : Positive t :=
  fun g hg => p g (List.mem_append_right _ hg)

theorem code_cons {e m : ℕ} {s t : List ℕ} (head : token e m s) (tail : code e m t) : code e m (s++t) := by
  obtain ⟨ts,ok,rfl⟩ := tail
  exact ⟨s::ts,by simpa only [List.forall_mem_cons] using And.intro head ok,rfl⟩

theorem encode {e m : ℕ} (ee : e≤1) {v : List ℕ} (pv : Positive v) (ok : accepts e m v) : code e m v := by
  match v with
  | [] => exact ⟨[],by simp,rfl⟩
  | g::v =>
    obtain ⟨pg,pt⟩ := pos_cons.mp pv
    obtain ⟨head,tail⟩ := ok
    by_cases small : g+2 ≤ m
    · exact code_cons (s:=[g]) (Or.inl ⟨g,pg,small,rfl⟩) (encode ee pt tail)
    · obtain ⟨s,t,valid,eq⟩ := (edge_long ee (by omega) head.1 pt).mp head
      subst v
      have shorter : t.length < (g::(s++t)).length := by simp
      exact code_cons (s:=g::s) (Or.inr ⟨g,s,pg,by omega,head.1,valid,rfl⟩)
        (encode ee (positive_drop pt) (drop e m s t tail))
termination_by v.length

theorem prefix_small {m : ℕ} (hm : 4 ≤ m) (e : ℕ) {v : List ℕ} (ok : accepts e m v) :
    accepts e m (1::v) ∧ accepts e m (2::v) ∧ accepts e m (1::1::v) := by
  have a : edge e m 1 v := edge_short (by omega) e v
  exact ⟨⟨a,ok⟩,⟨edge_short (by omega) e v,ok⟩,⟨edge_short (by omega) e _,a,ok⟩⟩

theorem push {e m : ℕ} (ee : e≤1) (hm : 4 ≤ m) {s t : List ℕ} (key : token e m s)
    (p : Positive (s++t)) (tail : accepts e m t) : accepts e m (s++t) := by
  rcases key with ⟨g,_,short,rfl⟩|⟨g,u,_,long,cap,suf,rfl⟩
  · exact ⟨edge_short short e t,tail⟩
  · have pt := (pos_cons.mp p).2
    refine ⟨(edge_long ee long cap pt).mpr ⟨u,t,suf,rfl⟩,?_⟩
    rcases suf with ⟨_,rfl|rfl⟩|⟨_,⟨_,rfl⟩|rfl⟩
    · exact (prefix_small hm e tail).1
    · exact (prefix_small hm e tail).2.1
    · exact (prefix_small hm e tail).2.1
    · exact (prefix_small hm e tail).2.2

theorem decode {e m : ℕ} (ee : e≤1) (hm : 4 ≤ m) {v : List ℕ} (pv : Positive v) (ok : code e m v) :
    accepts e m v := by
  obtain ⟨ts,good,rfl⟩ := ok
  induction ts with
  | nil => trivial
  | cons s ts ih =>
    have p : Positive (s++ts.flatten) := pv
    exact push ee hm (good s (by simp)) p (ih (fun t ht => good t (List.mem_cons_of_mem _ ht)) (positive_drop p))

theorem divisor_language {v : List ℕ} (p : Positive v) {m : ℕ} (hm : 4 ≤ m) :
    divides (anchors v) (target (v.sum+m) 2) ↔ 2∉anchors v ∧ code (headSize (anchors v)) m v := by
  rw [support_test p (by omega)]
  exact and_congr_right (fun _ => ⟨encode (head_bound _) p,decode (head_bound _) hm p⟩)

end LunarTokens
