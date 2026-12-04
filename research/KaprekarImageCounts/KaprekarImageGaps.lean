import KaprekarImageWords

/-! Unrestricted positive gap lists give precisely the one-step image histograms. -/
namespace KaprekarImageGaps
open KaprekarHistograms KaprekarIntervalWords KaprekarIntervalWeights KaprekarImageWords
open KaprekarWidth

def top (b : ℕ) := b-1
def u (b j : ℕ) := unit b (j:ℤ)
def pair (b j : ℕ) := u b j + u b (top b-j)
def marks (b a d : ℕ) := u b (b-a)+u b (top b-d)+u b (d-1)+u b a
def flatValue (b : ℕ) (pad : Bool) (w : ℕ) : Hist b := if pad then w • u b 0 else 0
def oneValue (b : ℕ) (pad : Bool) (a z : ℕ) : Hist b :=
  u b (b-a)+(if !pad && a==1 then 0 else u b (a-1))+z • u b (top b)

def mass (b : ℕ) (t : Multiset ℕ) : Hist b := (t.map (pair b)).sum
def manyValue (b a d : ℕ) (ps : Multiset ℕ) (z : ℕ) := marks b a d + mass b ps + z • u b (top b)
def gnat {b : ℕ} (e : Edge b) := (gap e).toNat

private theorem gap_ok {b : ℕ} {m : Fin b} {e : Edge b} (ok : around m e) :
    1≤gnat e ∧ gnat e<b ∧ (gnat e:ℤ)=gap e := by
  have h := ok.1
  unfold gnat gap digit at *
  omega

private theorem ordered_gap {b : ℕ} {o i : Edge b} (h : encloses o i) : gnat i≤gnat o := by
  obtain ⟨h₁,h₂⟩ := h
  unfold gnat gap
  omega

private theorem flat_eval {b : ℕ} (hb : 2≤b) (pad : Bool) (m : Fin b) (z : ℕ) :
    observed b pad (word m z [])=flatValue b pad z := by
  cases pad
  · simpa [observation,observed,flatValue] using congrArg Prod.snd (flat hb m z)
  · exact congrArg Prod.snd (padded_flat hb m z)

private theorem one_eval {b : ℕ} (hb : 2≤b) (pad : Bool) (m : Fin b) (z : ℕ) (e : Edge b)
    (ok : good m [e]) : observed b pad (word m z [e])=oneValue b pad (gnat e) z := by
  obtain ⟨pos,lt,cast⟩ := gap_ok (ok.2 e (by simp))
  have h1 : (b:ℤ)-gap e=(b-gnat e:ℕ) := by omega
  have h2 : gap e-1=(gnat e-1:ℕ) := by omega
  have h3 : (b:ℤ)-1=(top b:ℕ) := by unfold top; omega
  have eq : gap e=1 ↔ gnat e=1 := by omega
  cases pad
  · simpa [observation,observed,single,center,oneValue,u,h1,h2,h3,eq] using
      congrArg Prod.snd (one hb m z e ok)
  · simpa [paddedObservation,observed,paddedSingle,center,oneValue,u,h1,h2,h3] using
      congrArg Prod.snd (padded_one hb m z e ok)

private theorem middle_sum {b : ℕ} {m : Fin b} (es : List (Edge b))
    (valid : ∀ e∈es, around m e) :
    ((es.map inner).sum).2=mass b (es.map gnat) := by
  induction es with
  | nil => simp [mass]
  | cons e es ih =>
    obtain ⟨_,lt,cast⟩ := gap_ok (valid e (by simp))
    have eq : (b:ℤ)-1-gap e=(top b-gnat e:ℕ) := by unfold top; omega
    have rest := ih (fun v hv => valid v (by simp [hv]))
    simp only [List.map_cons,List.sum_cons,Prod.snd_add,rest]
    simp [KaprekarIntervalWeights.inner,mass,pair,u,eq,cast]

private theorem many_eval {b : ℕ} (hb : 2≤b) (pad : Bool) (m : Fin b) (z : ℕ)
    (o i : Edge b) (es : List (Edge b)) (ok : good m (o::(es++[i]))) :
    observed b pad (word m z (o::(es++[i])))=manyValue b (gnat o) (gnat i) (es.map gnat) z := by
  obtain ⟨po,lo,co⟩ := gap_ok (ok.2 o (by simp))
  obtain ⟨pi,li,ci⟩ := gap_ok (ok.2 i (by simp))
  have h1 : (b:ℤ)-gap o=(b-gnat o:ℕ) := by omega
  have h2 : (top b:ℤ)-gap i=(top b-gnat i:ℕ) := by unfold top; omega
  have h3 : gap i-1=(gnat i-1:ℕ) := by omega
  have h4 : (b:ℤ)-1=(top b:ℕ) := by unfold top; omega
  have mid := middle_sum es (fun e he => ok.2 e (by simp [he]))
  cases pad
  · simpa only [observed,observation,Bool.false_eq_true,↓reduceIte,Prod.snd_add,Prod.smul_snd,
      marked,center,manyValue,marks,u,mid,h1,h2,h3,h4,co] using congrArg Prod.snd (many hb m z o i es ok)
  · simpa only [observed,paddedObservation,↓reduceIte,Prod.snd_add,Prod.smul_snd,
      marked,center,manyValue,marks,u,mid,h1,h2,h3,h4,co] using congrArg Prod.snd (padded_many hb m z o i es ok)

private def low {b : ℕ} (hb : 2≤b) : Fin b := ⟨0,by omega⟩
private def edgeAt {b : ℕ} (hb : 2≤b) (p : ℕ) : Edge b :=
  (low hb,⟨p%b,Nat.mod_lt _ (by omega)⟩)

private theorem at_gap {b : ℕ} (hb : 2≤b) {p : ℕ} (hp : p<b) : gnat (edgeAt hb p)=p := by
  simp [gnat,gap,digit,edgeAt,low,Nat.mod_eq_of_lt hp]

private theorem at_good {b : ℕ} (hb : 2≤b) (ps : List ℕ) (ord : ps.Pairwise (·≥·))
    (v : ∀ p∈ps, 1≤p ∧ p<b) : good (low hb) (ps.map (edgeAt hb)) := by
  constructor
  · rw [List.pairwise_map]
    exact ord.imp_of_mem fun {x y} hx hy le => by
      simpa [encloses,edgeAt,low,digit,Nat.mod_eq_of_lt (v x hx).2,Nat.mod_eq_of_lt (v y hy).2] using le
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have h := v p hp
    simp [around,edgeAt,low,digit,Nat.mod_eq_of_lt h.2,show 0<p by omega]

/-- One flat output, one marked gap, or two marked ends enclosing an arbitrary gap multiset. -/
theorem raw_image {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) (y : Hist b) :
    y∈wordImage b pad w ↔ y=flatValue b pad w ∨
      (∃ a z : ℕ, 1≤a ∧ a<b ∧ 2+z=w ∧ y=oneValue b pad a z) ∨
      ∃ (a d : ℕ) (ps : Multiset ℕ) (z : ℕ), 1≤d ∧ d≤a ∧ a<b ∧
        (∀ p∈ps, d≤p ∧ p≤a) ∧ 2*(ps.card+2)+z=w ∧ y=manyValue b a d ps z := by
  rw [word_image_iff hb]
  constructor
  · rintro ⟨m,z,es,ok,sz,rfl⟩
    cases es with
    | nil =>
      have eq : z=w := by simpa using sz
      exact Or.inl (eq ▸ flat_eval hb pad m z)
    | cons o tail =>
      rcases List.eq_nil_or_concat' tail with rfl|⟨es,i,rfl⟩
      · have bounds := gap_ok (ok.2 o (by simp))
        exact Or.inr (.inl ⟨_,z,bounds.1,bounds.2.1,by simpa using sz,one_eval hb pad m z o ok⟩)
      · obtain ⟨first,rest⟩ := List.pairwise_cons.mp ok.1
        obtain ⟨_,_,last⟩ := List.pairwise_append.mp rest
        refine Or.inr (.inr ⟨gnat o,gnat i,es.map gnat,z,(gap_ok (ok.2 i (by simp))).1,
          ordered_gap (first i (by simp)),(gap_ok (ok.2 o (by simp))).2.1,?_,?_,many_eval hb pad m z o i es ok⟩)
        · intro p hp
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
          exact ⟨ordered_gap (last e he i (by simp)),ordered_gap (first e (by simp [he]))⟩
        · simpa [Nat.add_assoc] using sz
  · rintro (rfl|⟨a,z,pa,ba,sz,rfl⟩|⟨a,d,ps,z,pd,da,ab,range,sz,rfl⟩)
    · exact ⟨low hb,w,[],⟨by simp,by simp⟩,by simp,flat_eval hb pad _ _⟩
    · have ok := at_good hb [a] (by simp) (by simpa using And.intro pa ba)
      refine ⟨low hb,z,[edgeAt hb a],ok,by simpa using sz,?_⟩
      simpa only [at_gap hb ba] using one_eval hb pad _ z _ ok
    · let l := ps.sort (·≥·)
      have mem : ∀ p∈l, d≤p ∧ p≤a := fun p hp => range p ((Multiset.mem_sort (·≥·)).mp hp)
      have seq : (a::(l++[d])).Pairwise (·≥·) := by
        refine List.pairwise_cons.mpr ⟨?_,List.pairwise_append.mpr ⟨Multiset.pairwise_sort ..,by simp,?_⟩⟩
        · intro p hp; rcases List.mem_append.mp hp with h|h
          · exact (mem p h).2
          · exact List.mem_singleton.mp h ▸ da
        · intro p hp q hq; exact List.mem_singleton.mp hq ▸ (mem p hp).1
      have valid : ∀ p∈a::(l++[d]), 1≤p ∧ p<b := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · omega
        · rcases List.mem_append.mp hp with h|h
          · have := mem p h; omega
          · obtain rfl := List.mem_singleton.mp h; omega
      have ok : good (low hb) (edgeAt hb a :: (l.map (edgeAt hb)++[edgeAt hb d])) := by
        simpa using at_good hb _ seq valid
      have eq : (l.map (edgeAt hb)).map gnat=l := by
        rw [List.map_map]
        exact (List.map_congr_left (g:=id) (fun p hp => at_gap hb ((mem p hp).2.trans_lt ab))).trans (List.map_id _)
      have raw := many_eval hb pad _ z _ _ _ ok
      have coe : (l : Multiset ℕ)=ps := Multiset.sort_eq ..
      refine ⟨_,z,_,ok,?_,?_⟩
      · have length : l.length=ps.card := by simp [l]
        simpa [length,Nat.add_assoc] using sz
      · simpa only [eq,coe,at_gap hb ab,at_gap hb (da.trans_lt ab)] using raw

end KaprekarImageGaps
