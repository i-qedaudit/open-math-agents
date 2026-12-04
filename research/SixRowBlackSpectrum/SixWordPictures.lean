import SixWordLayout
import SixWordWeights
import SixStripInk
import CrosswordRigidity

/-! The word list without repetitions parametrizes every clue-optimal bounded picture. -/
namespace SixWordPictures
open SixWordLayout SixWordSearch SixWordWeights SixWordCriteria SixStripData SixBandWords
open SixStripDrawing SixStripUniqueness SixStripExtraction SixStripBoard SixStripReversal
open SixExtractSymmetry SixStripAdmissible SixZeroSeam
open CrosswordRigidity BlackBands BlackLower

def grid (s : ℕ) (p : Code) := picture 6 (dim s) (draw (decode s p))

theorem winner {s : ℕ} {p : Code} (hp : p ∈ codes s) : grid s p ∈ winners 6 (dim s) := by
  obtain ⟨_,v,z⟩ := decode_valid hp
  refine ⟨_,SixStripBoard.equivalence.1 ?_,rfl⟩
  by_cases zero : s=0
  · subst s
    exact valid_zero v (z rfl)
  · exact admissible (by omega) v

theorem represented {s : ℕ} {b : Picture 6 (dim s)} (hb : b ∈ winners 6 (dim s)) :
    ∃ p ∈ codes s, grid s p=b := by
  obtain ⟨g,ok,rfl⟩ := hb
  have localData := SixStripBoard.equivalence.2 ok
  let a := extract localData
  have z (eq : s=0) : central a.frame=true := by
    subst s
    exact recovered_central localData
  refine ⟨encode a,encode_valid (extracted_bounded localData) (consistent localData) z,?_⟩
  funext i j
  exact (equal_drawings (a:=decode s (encode a)) (b:=a) rfl (fun _ ht => encoded_value a ht) i j).trans
    (recovered localData i j.isLt)

theorem distinguishes {s : ℕ} {p q : Code} (hp : p ∈ codes s) (hq : q ∈ codes s)
    (eq : grid s p=grid s q) : p=q := by
  obtain ⟨f,b⟩ := unique (decode_valid hp).1 (decode_valid hq).1
    (fun i j hj => congrFun (congrFun eq i) ⟨j,hj⟩)
  have plen := ((mem_spec ..).1 hp).2.length
  have qlen := ((mem_spec ..).1 hq).2.length
  apply Prod.ext f
  apply List.ext_getElem (plen.trans qlen.symm)
  intro i hi hj
  rw [←value_eq hi,←value_eq hj]
  exact b i (by omega)

theorem position_sum (v : List ℕ) :
    (∑ t ∈ Finset.range v.length, excess (value v t))=energy v := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold energy
  rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [value_eq i.isLt]

theorem black_count {s : ℕ} {p : Code} (hp : p ∈ codes s) :
    blackSquares (grid s p)=6*s+2*score p := by
  obtain ⟨_,h⟩ := (mem_spec ..).1 hp
  have hb := (letter_positions _).1 h.valid
  rw [h.length] at hb
  have total := SixStripInk.total (decode s p) hb
  have sum := position_sum p.2
  rw [h.length] at sum
  change blackSquares (picture 6 (dim s) (draw (decode s p)))=_
  rw [picture_count,total]
  change 6*s+2*borderDark p.1+(∑ t ∈ Finset.range s,excess (value p.2 t))=_
  rw [sum]
  have even := words_even (codes_mem.1 hp).2
  unfold score halfEnergy
  omega

end SixWordPictures
