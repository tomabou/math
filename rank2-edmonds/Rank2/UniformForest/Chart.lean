import Rank2.UniformForest.Panels
import Rank2.Forest.Viewpoint

/-! Inexpensive projections of the physical headers. -/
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


theorem rooted_empty (m p : ℕ) : Rooted (Memory.empty m p) := fun i => nomatch i

theorem rooted_contract {J : Journal Y} {P : Draft J}
    (z : P.Report) (a : Fin m → Fin 2) : Rooted (Draft.contract z a) := by
  intro i
  have ht : ∀ a : Fin 2, a = opposite (opposite a) := by decide
  exact Prod.ext rfl (ht _)

theorem Rooted.promote {x : Y.Change} (hz : Rooted Y) (h : Memory.Preserves x) :
    Rooted (Memory.promote x h) := by exact hz

namespace Layout

@[macro_inline] def make (u : State m p) (d : Slots.Book m m)
    (hg : u.saved.Grouped d) (he : Rooted u.model) : Layout u.model :=
  ⟨u.saved.data,d,u.saved.ok,hg.valid,hg.owner,he⟩

@[macro_inline] def root (v : Layout Y) (i : Fin m) := Queue.root v.physical i

@[macro_inline] def area (v : Layout Y) (o : Ref Y) := zone v.physical o.root

theorem contains (v : Layout Y) (o : Ref Y) (i : Fin m) :
    v.area o i = Y.forest.set o.idx i := o.part v.valid i

@[macro_inline] def road (v : Layout Y) (o : Ref Y) : Road m :=
  ⟨m,v.grouped,o.root,v.slots⟩

theorem fits (v : Layout Y) (o : Ref Y) :
    (v.road o).Fits (Y.forest.set o.idx) := by
  intro i
  rw [← v.contains,area,zone,decide_eq_true_iff]
  exact Iff.of_eq (congrArg (· = some o.root) (v.owner i))

@[macro_inline] def pivot (v : Layout Y) (o : Ref Y) : Line m :=
  (o.root,opposite (v.physical.read o.root).pivot.2)

theorem pivot_eq (v : Layout Y) (o : Ref Y) :
    v.pivot o = Y.forest.inPivot o.idx := by
  rw [pivot,v.input o.idx,o.ok,v.valid.pivot]
  rfl

end Layout

namespace Chart

@[macro_inline] def pull {W : Wire} {z : Code W A}
    (t : Chart s c b) (h : EC z c w) (hc : w+b+2 ≤ c) :
    Chart (s.pull z) c (w+b+1) where
  layout := t.layout
  record := t.record
  ready := t.ready
  base := ⟨fun i => h.seq (t.base.slot i),hc⟩
  forecast := h.seq t.forecast

@[macro_inline] def mono {v d : ℕ} (t : Chart s c b) (hc : c ≤ v)
    (hb : b ≤ d) (hv : d+1 ≤ v) : Chart s v d where
  layout := t.layout
  record := t.record
  ready := t.ready
  base := ⟨fun i => (t.base.slot i).mono hc hb,hv⟩
  forecast := t.forecast.mono hc hb

@[macro_inline] def ask (t : Chart s c b) (x : Row f c k)
    (hc : max b k+b+528 ≤ c) (j : Line m) :
    FF' (s.ask f j) Notice.view c 18 := by
  rw [Sight.ask,← t.ready]
  exact asked t.layout.valid t.record t.base x t.forecast hc j

@[macro_inline] def atRow (t : Chart s c b)
    (hc : 2*b+528 ≤ c) (i j : Line m) :
    FF' (s.atRow i j) Notice.view c 18 :=
  t.ask (k:=b) (f:=fun _ => s.middle i)
    (fun l => t.base.slot (.core i l)) (by omega) j

@[macro_inline] def twice (t : Chart s c b)
    (hc : 2*b+528 ≤ c) (k i j : Line m) :
    FF' (s.twice k i j) Notice.view c 18 := by
  refine t.ask (f:=contrast s.current s.middle k i) (k:=0) (fun l => ?_) (by omega) j
  exact (((t.base.slot (.terminal k Board.live)).mul
      (t.base.slot (.core i l)) (by omega)).sub
    ((t.base.slot (.terminal i Board.live)).mul
      (t.base.slot (.core k l)) (by omega)) (by omega))

end Chart
end Queue
end Rank2.UniformForest
