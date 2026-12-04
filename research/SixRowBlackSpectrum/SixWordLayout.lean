import SixWordCriteria

/-! Position-by-position correspondence between finite band words and the strip layouts of grids. -/
namespace SixWordLayout
open SixStripData SixStripReversal SixBandWords SixWordSearch SixWordCriteria SixStripDrawing
open SixZeroSeam SixStripUniqueness

def value (v : List ℕ) (t : ℕ) := v[t]?.getD 0
theorem value_eq {v : List ℕ} {t : ℕ} (ht : t<v.length) : value v t=v[t] := by
  simp [value,List.getElem?_eq_getElem ht]

theorem letter_positions (v : List ℕ) : letters v ↔ ∀ t<v.length, value v t ∈ bands := by
  constructor
  · intro h t ht
    rw [value_eq ht]
    exact h _ (List.getElem_mem ..)
  · intro h y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.1 hy
    rw [← value_eq ht]
    exact h t ht

theorem path_positions (v : List ℕ) : v.IsChain Edge ↔
    ∀ t, t+1<v.length → Edge (value v t) (value v (t+1)) := by
  rw [List.isChain_iff_getElem]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [value_eq (by omega : t<v.length),value_eq ht]

theorem mirror_position {v : List ℕ} {t : ℕ} (ht : t<v.length) :
    value (mirror v) (v.length-1-t)=reflect (value v t) := by
  have hi : v.length-1-t<(mirror v).length := by simp [mirror]; omega
  rw [value_eq hi,value_eq ht]
  simp only [mirror,List.getElem_map,List.getElem_reverse]
  congr 2
  omega

theorem symmetry_positions (v : List ℕ) : mirror v=v ↔
    ∀ t<v.length, value v (v.length-1-t)=reflect (value v t) := by
  constructor
  · intro h t ht
    simpa only [h] using mirror_position ht
  · intro h
    apply List.ext_getElem (by simp [mirror])
    intro t ht hv
    rw [← value_eq ht,← value_eq hv]
    have back : v.length-1-t<v.length := by omega
    have a := mirror_position (v:=v) back
    have b := h _ back
    rw [show v.length-1-(v.length-1-t)=t by omega] at a b
    exact a.trans b.symm

theorem first_position (f : ℕ) (v : List ℕ) : (∀ x ∈ v.head?, starts f x=true) ↔
    (0<v.length → starts f (value v 0)=true) := by cases v <;> simp [value]

abbrev Code := ℕ × List ℕ
def decode (s : ℕ) (p : Code) : Layout s := ⟨p.1,value p.2⟩
def encode {s : ℕ} (a : Layout s) : Code := (a.frame,List.ofFn fun t : Fin s => a.bands t)

theorem encoded_value {s : ℕ} (a : Layout s) {t : ℕ} (ht : t<s) :
    value (encode a).2 t=a.bands t := by
  simp [encode,value,ht]

theorem mem_spec (s : ℕ) (p : Code) : p ∈ codes s ↔ p.1 ∈ frames ∧ Fits s p.1 p.2 := by
  obtain ⟨f,v⟩ := p
  rw [codes_mem,words_spec]

theorem decode_valid {s : ℕ} {p : Code} (hp : p ∈ codes s) :
    Bounded (decode s p) ∧ Consistent (decode s p) ∧ (s=0 → central p.1=true) := by
  obtain ⟨hf,h⟩ := (mem_spec ..).1 hp
  have each := (letter_positions _).1 h.valid
  have mir := (symmetry_positions _).1 h.symmetry
  have adj := (path_positions _).1 h.path
  have initial := (first_position ..).1 h.first
  rw [h.length] at each mir adj initial
  have zero hzero := (zero_test _ hf).1 (h.zero hzero)
  refine ⟨⟨(frame_mem.1 hf).1,fun t ht => band_small _ (each t ht)⟩,?_,fun eq => (zero eq).1⟩
  exact ⟨(frame_mem.1 hf).2,fun t ht => (band_mem.1 (each t ht)).2,mir,initial,adj,fun eq => (zero eq).2⟩

theorem encode_valid {s : ℕ} {a : Layout s} (ha : Bounded a) (v : Consistent a)
    (middleSeam : s=0 → central a.frame=true) : encode a ∈ codes s := by
  have hf := frame_mem.2 ⟨ha.1,v.frameOK⟩
  have len : (encode a).2.length=s := List.length_ofFn
  apply (mem_spec ..).2
  refine ⟨hf,len,(letter_positions _).2 ?_,(symmetry_positions _).2 ?_,(path_positions _).2 ?_,
    (first_position ..).2 ?_,fun eq => (zero_test _ hf).2 ⟨middleSeam eq,v.thin eq⟩⟩
  · rw [len]
    intro t ht
    rw [encoded_value _ ht]
    exact band_mem.2 ⟨ha.2 _ ht,v.bandOK _ ht⟩
  · rw [len]
    intro t ht
    rw [encoded_value _ (by omega),encoded_value _ ht]
    exact v.turned _ ht
  · rw [len]
    intro t ht
    rw [encoded_value _ (by omega),encoded_value _ ht]
    exact v.joins _ ht
  · rw [len]
    intro hs
    rw [encoded_value _ hs]
    exact v.initial hs

theorem equal_drawings {s : ℕ} {a b : Layout s} (f : a.frame=b.frame)
    (bandsEq : ∀ t<s, a.bands t=b.bands t) (i j : ℕ) : draw a i j=draw b i j := by
  unfold draw
  split
  · rw [f]
  · split
    · rw [bandsEq _ (by omega)]
    · rw [f]

end SixWordLayout
