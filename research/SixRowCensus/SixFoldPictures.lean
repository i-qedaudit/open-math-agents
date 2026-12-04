import SixFoldRealization

/-! The path-to-picture map is injective and represents every admissible coloring. -/
namespace SixFoldPictures
open SixFoldWords SixFoldState SixFoldSymmetry SixFoldRules SixFoldPaths SixFoldCensus SixFoldArcs SixFoldRealization
open CrosswordRigidity FerlandBounds RectGrid
open WeakGrid (Board)

theorem all_encoded (n : ℕ) (g : Board) : ∀ m ∈ encode n g,m<64 := by
  rintro m h
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.1 h
  simp only [encode,List.getElem_ofFn]
  exact (encodes _).1

theorem complete {o : Bool} {t : ℕ} {g : Board} (ok : Rules 6 (width o t) g) :
    ∃ p ∈ draws o t 0,display o t p=picture 6 (width o t) g ∧ p.clues=clues 6 (width o t) g := by
  let w := encode (width o t) g
  have len : w.length=width o t := encode_length ..
  have rotation : right w=w := encode_turn ok.turn
  have bound : ∀ m ∈ w,m<64 := all_encoded (width o t) g
  have same (i : ℕ) (hi : i<6) (j : ℕ) (hj : j<width o t) : g i j=grid w i j :=
    (encode_color _ _ _ _ hi hj).symm
  obtain ⟨valid,scoreEq⟩ := bounded_congr same ok
  have board : Rules 6 w.length (grid w) := len.symm ▸ valid
  let l := w.take t
  let m := midpoint o w t
  have lb : ∀ z ∈ l,z<64 := fun z h => bound z (List.mem_of_mem_take h)
  have cs : m ∈ options o := center_name len rotation bound board.three.2
  have whole : folded o l m=w := recover len rotation
  obtain ⟨pass,mid⟩ := (equivalence l o m lb cs).mp (whole.symm ▸ board)
  let p : Trace := ⟨l,m,score 0 o m l,pairs o m l⟩
  have lenL : l.length=t := by
    have le : t ≤ w.length := by rw [len]; unfold width; omega
    simp [l,le]
  have mem : p ∈ draws o t 0 := (accepted o t p).mpr ⟨lenL,pass,mid,rfl,rfl⟩
  refine ⟨p,mem,?_,?_⟩
  · funext i j
    change grid (folded o l m) i j=g i j
    rw [whole]
    exact (same i i.isLt j j.isLt).symm
  · have h := (sound mem).2.1
    change clues 6 (width o t) (grid (folded o l m))=p.clues at h
    rw [whole] at h
    exact h.symm.trans scoreEq.symm

theorem encode_congr (n : ℕ) (f g : Board) (same : ∀ i<6, ∀ j<n,f i j=g i j) : encode n f=encode n g := by
  unfold encode
  apply congrArg List.ofFn
  funext j
  apply congrArg pack
  exact funext (fun i => same i i.isLt j j.isLt)

theorem injective {o : Bool} {t : ℕ} {p q : Trace} (hp : p ∈ draws o t 0) (hq : q ∈ draws o t 0)
    (same : display o t p=display o t q) : p=q := by
  obtain ⟨lp,pp,mp,sp,bp⟩ := (accepted o t p).mp hp
  obtain ⟨lq,pq,mq,sq,bq⟩ := (accepted o t q).mp hq
  let X := folded o p.left p.center
  let Y := folded o q.left q.center
  have lenX : X.length=width o t := (folded_width ..).trans (congrArg (width o) lp)
  have lenY : Y.length=width o t := (folded_width ..).trans (congrArg (width o) lq)
  have encX := from_masks X (all_small _ _ _ (small_left pp) (centered_option mp))
  have encY := from_masks Y (all_small _ _ _ (small_left pq) (centered_option mq))
  rw [lenX] at encX
  rw [lenY] at encY
  have words : X=Y := encX.symm.trans ((encode_congr _ _ _ (fun i hi j hj =>
    congrFun (congrFun same ⟨i,hi⟩) ⟨j,hj⟩)).trans encY)
  have xl : X.take t=p.left := lp ▸ take_left o p.left p.center
  have yl : Y.take t=q.left := lq ▸ take_left o q.left q.center
  have xm : midpoint o X t=p.center := lp ▸ mid_mask o p.left _ (centered_option mp)
  have ym : midpoint o Y t=q.center := lq ▸ mid_mask o q.left _ (centered_option mq)
  have a := xl.symm.trans ((congrArg (List.take t) words).trans yl)
  have b := xm.symm.trans ((congrArg (fun W => midpoint o W t) words).trans ym)
  obtain ⟨L,M,S,B⟩ := p
  obtain ⟨l,m,s,z⟩ := q
  change L=l at a
  change M=m at b
  subst l m
  simp only [Trace.mk.injEq,true_and]
  exact ⟨sp.trans sq.symm,bp.trans bq.symm⟩

end SixFoldPictures
