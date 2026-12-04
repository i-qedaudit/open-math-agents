import LunarCatalog

/-! Handling the forbidden position two at the initial end of a token word. -/
namespace LunarEntries
open LunarCatalog LunarEnumeration LunarAlphabet LunarTokens LunarWords LunarSupports

def front (single : Bool) (d n : ℕ) :=
  [] :: join (rest single d) (LunarEnumeration.bounded (alphabet single d) n)

def objects (single : Bool) (d n : ℕ) :=
  if single then front single d n else (front single d n).map ([1]++·)

def Starts (g : ℕ) (w : List ℕ) := ∃ t,w=g::t
def avoid (single : Bool) (w : List ℕ) := ¬Starts 1 w ∧ (single=true → ¬Starts 2 w)

theorem small_token {e d g : ℕ} (hd : 3 ≤ d) (small : g≤2) {s : List ℕ} (t : List ℕ)
    (ok : token e (d+1) s) : Starts g (s++t) ↔ s=[g] := by
  rcases ok with ⟨k,_,_,rfl⟩|⟨k,u,_,lo,_,_,rfl⟩
  · simp [Starts]
  · simp [Starts,show k≠g by omega]

theorem avoid_token (single : Bool) {d : ℕ} (hd : 3 ≤ d) {s : List ℕ} (t : List ℕ)
    (ok : token (mode single) (d+1) s) : avoid single (s++t) ↔ s∉initials single := by
  have one := small_token (g:=1) hd (by decide) t ok
  have two := small_token (g:=2) hd (by decide) t ok
  cases single <;> simp [avoid,initials,one,two]

theorem front_iff (single : Bool) {d n : ℕ} (hd : 3 ≤ d) (w : List ℕ) (cap : w.sum ≤ n) :
    w∈front single d n ↔ code (mode single) (d+1) w ∧ avoid single w := by
  rw [front,List.mem_cons,mem_join]
  constructor
  · rintro (rfl|⟨s,hs,t,ht,rfl⟩)
    · exact ⟨⟨[],by simp,rfl⟩,by simp [avoid,Starts]⟩
    · obtain ⟨full,skip⟩ := (rest_iff single hd s).mp hs
      have head := (alphabet_iff single hd s).mp full
      have room : t.sum ≤ n := by rw [List.sum_append] at cap; omega
      exact ⟨code_cons head ((free_iff single hd t room).mp ht),(avoid_token single hd t head).mpr skip⟩
  · rintro ⟨⟨ts,all,rfl⟩,skip⟩
    cases ts with
    | nil => exact Or.inl rfl
    | cons s ts =>
      have head := all s (by simp)
      have body : code (mode single) (d+1) ts.flatten :=
        ⟨ts,fun t ht => all t (List.mem_cons_of_mem _ ht),rfl⟩
      have hs := (rest_iff single hd s).mpr ⟨(alphabet_iff single hd s).mpr head,(avoid_token single hd ts.flatten head).mp skip⟩
      have room : ts.flatten.sum ≤ n := by simp only [List.flatten_cons,List.sum_append] at cap; omega
      exact Or.inr ⟨s,hs,ts.flatten,(free_iff single hd _ room).mpr body,rfl⟩

theorem code_one {e d : ℕ} (hd : 3 ≤ d) (t : List ℕ) :
    code e (d+1) (1::t) ↔ code e (d+1) t := by
  have head : token e (d+1) [1] := Or.inl ⟨1,by decide,by omega,rfl⟩
  constructor
  · rintro ⟨ts,ok,eq⟩
    cases ts with
    | nil => simp at eq
    | cons s ts =>
      have eq' : s++ts.flatten=[1]++t := eq
      exact ⟨ts,fun w hw => ok w (List.mem_cons_of_mem _ hw),(split_token (ok s (by simp)) head eq').2⟩
  · exact code_cons (s:=[1]) head

theorem object_iff (single : Bool) {d n : ℕ} (hd : 3 ≤ d) {w : List ℕ} (p : Positive w) (cap : w.sum ≤ n) :
    w∈objects single d n ↔ divides (anchors w) (target (w.sum+(d+1)) 2) ∧ headSize (anchors w)=mode single := by
  rw [divisor_language p (by omega)]
  cases single with
  | true =>
    rw [objects,if_pos rfl,front_iff _ hd _ cap]
    have hi := one_iff p
    have ht := two_iff p
    change (code 1 (d+1) w ∧ (¬Starts 1 w ∧ (true=true → ¬Starts 2 w))) ↔ _
    change 1∈anchors w ↔ Starts 1 w at hi
    change 2∈anchors w ↔ Starts 2 w ∨ ∃ t,w=1::1::t at ht
    have sub : (∃ t,w=1::1::t) → Starts 1 w := by rintro ⟨t,h⟩; exact ⟨1::t,h⟩
    by_cases a : 1∈anchors w <;> simp only [headSize,mode,a,↓reduceIte] <;> tauto
  | false =>
    simp only [objects,Bool.false_eq_true,if_false,List.mem_map]
    constructor
    · rintro ⟨t,ht,rfl⟩
      have room : t.sum ≤ n := by simp at cap; omega
      obtain ⟨legal,avoid'⟩ := (front_iff false hd _ room).mp ht
      have one := first_mem 1 t
      have no : 1∉anchors t := fun x => avoid'.1 ((one_iff (pos_cons.mp p).2).mp x)
      have two : 2∉anchors (1::t) := fun x => no ((shifted (by decide : 0<1) t 1).mp x)
      simpa only [List.singleton_append,headSize,one,if_pos,mode,Bool.false_eq_true,if_false,and_true] using
        And.intro two ((code_one hd t).mpr legal)
    · rintro ⟨⟨two,legal⟩,e⟩
      have one : 1∈anchors w := by by_contra no; simp [headSize,mode,no] at e
      obtain ⟨t,rfl⟩ := (one_iff p).mp one
      have room : t.sum ≤ n := by simp at cap; omega
      have no : ¬Starts 1 t := fun h => two ((shifted (by decide : 0<1) t 1).mpr ((one_iff (pos_cons.mp p).2).mpr h))
      have tcode : code (mode false) (d+1) t := by
        rw [e] at legal
        exact (code_one hd t).mp legal
      exact ⟨t,(front_iff false hd t room).mpr ⟨tcode,no,by simp⟩,rfl⟩

end LunarEntries
