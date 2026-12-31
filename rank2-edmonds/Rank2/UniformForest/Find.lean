import Rank2.UniformForest.Primary
import Rank2.UniformForest.Surface

/-! Old projected witnesses are kept in two physical option arrays.
A fresh query is made only when the appropriate array has no witness. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}


structure Entries (book : Archive O) where
  values : Vector (Option (Entrance m p)) m
  valid : ∀ i, values.get i = (book.second i).map Archive.entry

structure Rays (W : Archive.Advice book H) where
  values : Vector (Option (Ray m p)) m
  valid : ∀ i, values.get (atRoot Y i) = (W i).map Archive.ray

structure Flags (Y : Memory m p) (S : Finset Y.nodes) where
  contains : Fin m → Bool
  valid : ∀ i, contains (atRoot Y i) = true ↔ i ∈ S

variable [Fintype I] [DecidableEq I]

@[macro_inline] def toEntry (z : Entry Y) : Entrance m p :=
  ⟨z.1,badge false z.2.memo⟩

theorem map_entry (r : Option (Entry Y)) :
    r.map toEntry = (r.map Entry.view).map
      (fun i => (⟨i.1,i.2.2.badge false⟩ : Entrance m p)) := by
  cases r <;> rfl

@[macro_inline] def find (t : Chart s c b) (a : Columns e) (v : Entries book)
    (h : ∀ i j, EC (z₁ i j) c w) (hc : 2*b+w+528 ≤ c) (i : Fin m) :
    FF (Reserve.find s book e z₁ i) c 27 := by

  rw [Reserve.find]
  refine FF'.byBit (on t.layout.physical i) (by rw [on,t.layout.valid.live])
    (fun _ => (FF'.label (view:=id) none).pad) (fun _ => ?_)
  refine FF'.byOption (v.values.get i) (fun hv => ?_) (fun r hv => ?_)
  · have hh : book.second i = none := by simpa only [v.valid,Option.map_eq_none_iff] using hv
    rw [hh]
    refine (t.secondary a h hc i).bind (b':=2) ?_
    intro z
    rw [←map_entry]
    exact FF'.label (view:=id) (z.map toEntry)
  · have tv := Option.map_eq_some_iff.mp ((v.valid i).symm.trans hv)
    rw [tv.choose_spec.1]
    dsimp only
    rw [tv.choose_spec.2]
    exact (FF'.label (view:=id) (some r)).pad

open scoped Classical in
@[macro_inline] def respond (t : Chart s c b) (a : Columns e)
    (v : Rays W₀) (d : Flags Y U) (p₀ : Panels Y U R c w)
    (h : ∀ i j, EC (z₁ i j) c w) (x : ∀ i, EC (a₁ i ()) c k)
    (hc : 2*b+k+w+528 ≤ c) (o : Ref Y) :
    FF (Reserve.respondOn H book s e a₁ z₁ R U W₀ o.idx) c 24 := by
  rw [Reserve.respondOn]
  refine FF'.byTag (allTrue (d.contains o.root) (t.layout.physical.read o.root).selected true)
    ?_ (fun hu => ?_) (fun _ => (FF'.label (view:=id) none).pad)

  · rw [allTrue,Bool.and_true,o.ok,Bool.and_eq_true,d.valid,t.layout.valid.selected]
    rfl
  · have hm := v.valid o.idx
    rw [← show o.root = atRoot Y o.idx from o.ok] at hm
    unfold Reserve.inspect
    refine FF'.byOption (v.values.get o.root) (fun hv => ?_) (fun r hv => ?_)
    · have hh : W₀ o.idx = none := by simpa only [hm,Option.map_eq_none_iff] using hv
      rw [hh]
      exact Surface.expose t o hu.2 a (p₀ o hu.1) h x hc
    · have tv := Option.map_eq_some_iff.mp (hm.symm.trans hv)
      rw [tv.choose_spec.1]
      dsimp only
      rw [tv.choose_spec.2]
      exact (FF'.label (view:=id) (some r)).pad

end Queue
end Rank2.UniformForest
