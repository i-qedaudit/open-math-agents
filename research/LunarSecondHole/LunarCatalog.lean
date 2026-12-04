import LunarEnumeration

/-! Each freely encoded gap word occurs once, and its degree bounds its token count. -/
namespace LunarCatalog
open LunarAlphabet LunarEnumeration LunarTokens
open LunarWords (Positive)

theorem token_pos {e m : ℕ} {s : List ℕ} (ok : token e m s) :
    Positive s ∧ 0<s.sum := by
  rcases ok with ⟨g,pg,_,rfl⟩|⟨g,u,pg,_,_,sf,rfl⟩
  · simp [LunarWords.Positive,pg]
  · rcases sf with ⟨_,rfl|rfl⟩|⟨_,⟨_,rfl⟩|rfl⟩ <;> simp [LunarWords.Positive,pg]

theorem length_bound {e m : ℕ} (ts : List (List ℕ)) (ok : ∀ t∈ts,token e m t) :
    ts.length ≤ ts.flatten.sum ∧ Positive ts.flatten := by
  induction ts with
  | nil => simp [LunarWords.Positive]
  | cons s ts ih =>
    obtain ⟨ps,ls⟩ := token_pos (ok s (by simp))
    obtain ⟨lt,pt⟩ := ih (fun w hw => ok w (List.mem_cons_of_mem _ hw))
    refine ⟨by simp only [List.length_cons,List.flatten_cons,List.sum_append]; omega,?_⟩
    intro g hg
    rcases List.mem_append.mp hg with a|b
    · exact ps g a
    · exact pt g b

theorem free_iff (single : Bool) {d : ℕ} (hd : 3 ≤ d) (v : List ℕ) {n : ℕ} (cap : v.sum ≤ n) :
    v∈bounded (alphabet single d) n ↔ code (mode single) (d+1) v := by
  rw [mem_bounded,code]
  constructor
  · rintro ⟨ts,_,ok,rfl⟩
    exact ⟨ts,fun t ht => (alphabet_iff single hd t).mp (ok t ht),rfl⟩
  · rintro ⟨ts,ok,rfl⟩
    exact ⟨ts,((length_bound ts ok).1).trans cap,fun t ht => (alphabet_iff single hd t).mpr (ok t ht),rfl⟩

theorem alphabet_nodup (single : Bool) (d : ℕ) : (alphabet single d).Nodup := by
  rw [alphabet,List.nodup_append']
  refine ⟨(List.nodup_range).map ?_,?_,?_⟩
  · intro i j h
    have := List.cons.inj h
    omega
  · cases single <;> simp [extras]
  · intro t ht ht'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    cases single <;> simp [extras] at ht'

theorem join_nodup {e m : ℕ} {a b : List (List ℕ)} (ha : a.Nodup) (hb : b.Nodup)
    (ok : ∀ t∈a,token e m t) : (join a b).Nodup := by
  rw [join,List.nodup_flatMap]
  constructor
  · exact fun s _ => hb.map (List.append_right_injective s)
  · apply ha.imp_of_mem
    intro s t hs ht ne
    apply List.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hy'
    exact ne (split_token (ok s hs) (ok t ht) eq.symm).1

theorem nil_outside {e m : ℕ} {a b : List (List ℕ)} (ok : ∀ t∈a,token e m t) :
    []∉join a b := by
  intro h
  obtain ⟨s,hs,t,_,eq⟩ := mem_join.mp h
  exact nonempty_token (ok s hs) (List.append_eq_nil_iff.mp eq).1

theorem bounded_nodup (single : Bool) {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    (bounded (alphabet single d) n).Nodup := by
  induction n with
  | zero => simp [bounded]
  | succ n ih =>
    let ok (t : List ℕ) (ht : t∈alphabet single d) := (alphabet_iff single hd t).mp ht
    exact List.nodup_cons.mpr ⟨nil_outside ok,join_nodup (alphabet_nodup _ _) ih ok⟩

def initials (single : Bool) : List (List ℕ) := if single then [[1],[2]] else [[1]]
def rest (single : Bool) (d : ℕ) := (alphabet single d).drop (initials single).length

theorem start_split (single : Bool) {d : ℕ} (hd : 3 ≤ d) :
    alphabet single d=initials single++rest single d := by
  obtain ⟨k,rfl⟩ : ∃ k,d=k+3 := ⟨d-3,by omega⟩
  have e (s : Bool) : ∃ l, alphabet s (k+3)=[1]::[2]::l := by
    unfold alphabet
    rw [show k+3-1=k+1+1 by omega,@List.range_succ_eq_map (k+1),@List.range_succ_eq_map k]
    simp
  obtain ⟨l,h⟩ := e single
  simp only [rest,h]
  cases single <;> simp [initials]

theorem rest_iff (single : Bool) {d : ℕ} (hd : 3 ≤ d) (s : List ℕ) :
    s∈rest single d ↔ s∈alphabet single d ∧ s∉initials single := by
  have eq := start_split single hd
  have np := alphabet_nodup single d
  rw [eq,List.nodup_append'] at np
  rw [eq,List.mem_append]
  exact ⟨fun h => ⟨Or.inr h,fun hs => np.2.2 hs h⟩,fun ⟨h,ni⟩ => h.resolve_left ni⟩

end LunarCatalog
