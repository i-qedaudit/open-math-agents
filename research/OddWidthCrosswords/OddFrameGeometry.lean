import OddFrameDrawing

/-! Verify rotation, column legality and all white connections for the drawn odd-width grid. -/
namespace OddFrameGeometry
open OddFrameData OddStripTests OddFrameProfile OddFrameBoard OddFrameDrawing
open SixWhiteColumns SixStripBits SixColumnCoding BlackBands
open FerlandBounds (Symmetric)

theorem rotation {s f : ℕ} {a : ℕ → ℕ} (v : Valid s f a) : Symmetric 6 (width s) (draw s f a) := by
  intro i hi j hj
  rcases positions hj with left|⟨k,hk,rfl⟩|⟨t,ht,d,hd,rfl⟩|⟨d,hd,rfl⟩
  · rw [show width s-1-j=3+4*s+(1-j) by unfold width; omega,back,front _ _ _ _ left,
        show 5-(5-i)=i by omega,show 1-(1-j)=j by omega]
  · rw [show width s-1-(4*k+2)=4*(s-k)+2 by unfold width; omega,full _ _ _ (by omega),full _ _ _ hk]
  · have rev : width s-1-index t d=index (s-1-t) (2-d) := by unfold width index; omega
    rw [rev,inner _ _ _ (by omega) (by omega),inner _ _ _ ht hd,v.path.reflection t ht]
    let row : Fin 6 := ⟨5-i,by omega⟩
    let pos : Fin 3 := ⟨2-d,by omega⟩
    have eq := mirror_pixels _ (v.path.alphabet t ht) row pos
    change bit (mirror (a t)) (5-i) (2-d)=bit (a t) (5-(5-i)) (2-(2-d)) at eq
    simpa only [show 5-(5-i)=i by omega,show 2-(2-d)=d by omega] using eq
  · rw [show width s-1-(3+4*s+d)=1-d by unfold width; omega,front _ _ _ _ (by omega),back]

theorem cols {s f : ℕ} {a : ℕ → ℕ} {j : ℕ} (hj : j<width s) : test (fun i => draw s f a i j) := by
  rcases positions hj with left|⟨k,hk,rfl⟩|⟨t,ht,d,hd,rfl⟩|⟨d,hd,rfl⟩
  · simp_rw [front _ _ _ _ left]
    exact (column_codes ⟨SixStripData.digit f j,digit_lt ..⟩).1
  · simp_rw [full _ _ _ hk]
    exact (by decide : test (fun _ => true))
  · simp_rw [inner _ _ _ ht hd]
    exact (column_codes ⟨SixStripData.digit (a t) d,digit_lt ..⟩).1
  · let z : Fin 10 := ⟨SixStripData.digit f (1-d),digit_lt ..⟩
    have eq : (fun i : Fin 6 => draw s f a i (3+4*s+d))=mask ⟨SixStripData.flip z,flip_small z⟩ :=
      funext fun i => (back ..).trans (flip_palette z i).symm
    rw [eq]
    exact (column_codes _).1

def Bridge (s f : ℕ) (a : ℕ → ℕ) (j : ℕ) := ∃ i : Fin 6, draw s f a i j=true ∧ draw s f a i (j+1)=true

theorem first_bridge {s f : ℕ} {a : ℕ → ℕ} (v : Valid s f a) : Bridge s f a 0 := by
  obtain ⟨i,live⟩ := (cols (s:=s) (f:=f) (a:=a) (j:=0) (by unfold width; omega)).1
  have one := (frame_test ⟨f,(frame_mem.1 v.frame).1⟩).1 (frame_mem.1 v.frame).2 i ((front _ _ _ _ (by decide : 0<2)).symm.trans live)
  exact ⟨i,live,(front _ _ _ _ (by decide : 1<2)).trans one⟩

theorem all_bridges {s f : ℕ} {a : ℕ → ℕ} (v : Valid s f a) {j : ℕ} (hj : j+1<width s) : Bridge s f a j := by
  rcases positions (show j<width s by omega) with left|⟨k,hk,rfl⟩|⟨t,ht,d,hd,rfl⟩|⟨d,hd,rfl⟩
  · rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact first_bridge v
    · obtain ⟨i,live⟩ := (cols (s:=s) (f:=f) (a:=a) (j:=1) (by unfold width; omega)).1
      exact ⟨i,live,full _ _ _ (Nat.zero_le s)⟩
  · obtain ⟨i,live⟩ := (cols (f:=f) (a:=a) hj).1
    exact ⟨i,full _ _ _ hk,live⟩
  · have hNext : index t d+1=index t (d+1) := by unfold index; omega
    by_cases active : d+1<3
    · obtain ⟨sa,sb,_⟩ := (band_test ⟨a t,(band_mem.1 (v.path.alphabet t ht)).1⟩).1 (band_mem.1 (v.path.alphabet t ht)).2
      have hop : step (SixStripData.col (a t) d) (SixStripData.col (a t) (d+1)) := by
        rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
        · exact sa
        · exact sb
      obtain ⟨i,live,next⟩ := hop
      exact ⟨i,(inner _ _ _ ht hd).trans live,hNext.symm ▸ (inner _ _ _ ht active).trans next⟩
    · have eq : index t d+1=4*(t+1)+2 := by unfold index; omega
      obtain ⟨i,live⟩ := (cols (f:=f) (a:=a) (j:=index t d) (by omega : index t d<width s)).1
      exact ⟨i,live,eq ▸ full _ _ _ (by omega)⟩
  · have zero : d=0 := by unfold width at hj; omega
    subst d
    obtain ⟨i,live,next⟩ := first_bridge v
    have p := rotation v i i.isLt 1 (by unfold width; omega)
    have q := rotation v i i.isLt 0 (by unfold width; omega)
    rw [show width s-1-1=3+4*s+0 by unfold width; omega] at p
    rw [show width s-1-0=3+4*s+0+1 by unfold width; omega] at q
    exact ⟨reverseRow i,p.trans next,q.trans live⟩

theorem qualifies {s f : ℕ} {a : ℕ → ℕ} (v : Valid s f a) : Local s (draw s f a) := by
  refine ⟨fun i hi => legal_row v ⟨i,hi⟩,fun _ hj => cols hj,?_,rotation v⟩
  intro j hj
  obtain ⟨i,p,q⟩ := all_bridges v hj
  exact ⟨i,i.isLt,p,q⟩

end OddFrameGeometry
