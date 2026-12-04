import ElevenFixedWeights

/-! The 55 exterior intervals and the innermost interval and centre determine the initial box. -/
namespace ElevenSpecialBoxes
open KaprekarDigits KaprekarNatural NinePairs NestedKaprekarBands NestedKaprekarGeometry
open KaprekarFixedBalance KaprekarFixedObstruction KaprekarBoxCertificate ElevenFixedWeights

def alphabet : List ℤ := (List.range 11).map fun i : ℕ => (i:ℤ)
def intervals : List Edge := alphabet.flatMap fun a =>
  ((alphabet.filter (fun b => decide (a < b))).map fun b => (a,b))
def centers (i : Edge) : List (Option ℤ) :=
  none :: (alphabet.filter (fun c => decide (i.1 ≤ c ∧ c ≤ i.2))).map some
def keys (o : Edge) : List Key :=
  (intervals.filter (fun i => decide (contains o i))).flatMap fun i =>
    (centers i).map fun c => ⟨o,i,c⟩
def choices (k : Key) := intervals.filter fun e =>
  decide (contains k.outer e ∧ contains e k.inner)

def one (k : Key) (t : Trace) :=
  check 10 rows catalog k t {k.outer,k.inner} (choices k)

def bundle : List Key → List Trace → Bool
  | [], [] => true
  | k::ks, t::ts => one k t && bundle ks ts
  | _, _ => false

theorem member {ks : List Key} {ts : List Trace} (passed : bundle ks ts=true)
    {k : Key} (mem : k ∈ ks) : ∃ t, one k t=true := by
  induction ks generalizing ts with
  | nil => simp at mem
  | cons j js ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [bundle,Bool.and_eq_true] at passed
      obtain ⟨first,rest⟩ := passed
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨t,first⟩
      · exact ih rest mem

theorem digit_mem (d : ℤ) : d ∈ alphabet ↔ 0 ≤ d ∧ d ≤ 10 := by
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    have lt : n<11 := List.mem_range.mp hn
    omega
  · rintro ⟨lo,hi⟩
    exact List.mem_map.mpr ⟨d.toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg lo⟩

theorem interval_mem (e : Edge) : e ∈ intervals ↔ 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 10 := by
  obtain ⟨a,b⟩ := e
  constructor
  · intro he
    obtain ⟨x,hx,ys⟩ := List.mem_flatMap.mp he
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp ys
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨hm,less⟩ := List.mem_filter.mp hy
    exact ⟨((digit_mem _).mp hx).1,of_decide_eq_true less,((digit_mem _).mp hm).2⟩
  · rintro ⟨lo,lt,hi⟩
    refine List.mem_flatMap.mpr ⟨a,(digit_mem a).mpr ⟨lo,by omega⟩,?_⟩
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨(digit_mem b).mpr ⟨by omega,hi⟩,decide_eq_true lt⟩,rfl⟩

theorem whole {rs : List Band} {m : ℤ} {z : ℕ}
    (ne : rs≠[]) (positive : copiesPositive rs)
    (ch : chain (NestedKaprekarBands.midpoint m z) (edges rs))
    (outer : inside 0 10 (NestedKaprekarBands.midpoint m z) (edges rs))
    (balance : ∀ f : ℤ → ℤ, totalLoss 10 f rs+(z:ℤ)*(f m-f 10)=correction 10 f (edges rs))
    (allChecked : ∀ o ∈ intervals, ∃ ts, bundle (keys o) ts=true) :
    (edges rs,NestedKaprekarBands.midpoint m z) ∈ catalog := by
  let es := edges rs
  let c := NestedKaprekarBands.midpoint m z
  have en : es≠[] := by simpa [es,edges] using ne
  let o := es.head en
  let i := es.getLast en
  have first : es.head?=some o := List.head?_eq_some_head en
  have last : es.getLast?=some i := List.getLast?_eq_some_getLast en
  have top : o ∈ es := List.head_mem en
  have bot : i ∈ es := List.getLast_mem en
  have ⟨bound,mid⟩ := extremes ch first last
  have area : 0 ≤ o.1 ∧ o.2 ≤ 10 := by
    obtain ⟨tail,he⟩ := List.head?_eq_some_iff.mp first
    change inside 0 10 c es at outer
    rw [he] at outer
    exact outer
  have allI (e : Edge) (he : e ∈ es) : e ∈ intervals := by
    obtain ⟨⟨x,y⟩,_,lt⟩ := bound e he
    exact (interval_mem e).mpr ⟨area.1.trans x,lt,y.trans area.2⟩
  let k : Key := ⟨o,i,c⟩
  have center : c ∈ centers i := by
    cases eq : c with
    | none => simp [centers]
    | some d =>
      have dz := mid d eq
      have ri := (interval_mem _).mp (allI i bot)
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d,List.mem_filter.mpr
        ⟨(digit_mem d).mpr ⟨by omega,by omega⟩,decide_eq_true dz⟩,rfl⟩)
  have kmem : k ∈ keys o := List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr
    ⟨allI i bot,decide_eq_true (bound i bot).1⟩,List.mem_map.mpr ⟨c,center,rfl⟩⟩
  obtain ⟨ts,yes⟩ := allChecked o (allI o top)
  obtain ⟨t,pass⟩ := member yes kmem
  have correct (f : ℤ → ℤ) : rhs 10 k f=correction 10 f es := by
    simp [k,rhs,correction,largest,smallest,first,last]
  have feasible : Feasible 10 k es := by
    refine ⟨ordered ch,?_⟩
    intro f req need ok nonneg
    rw [correct]
    exact KaprekarFixedSupport.necessary positive f (balance f) req need ok nonneg
  apply sound catalog_ordered feasible t (req:={o,i}) (allow:=choices k) _ _ pass
  · intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact top
    · exact bot
  · intro e he
    exact List.mem_filter.mpr ⟨allI e he,decide_eq_true ⟨(bound e he).1,(bound e he).2.1⟩⟩

end ElevenSpecialBoxes
