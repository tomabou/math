import Rank2.UniformForest.Series
import Rank2.UniformForest.Scored

/-! An ordered rectangular search using ordinal row and column readers.
Only the visited prefix is generated. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Screening

variable {B E : Support m} {A : Wire} {c : ℕ}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {a : Bank A (Line m) Unit} {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {x : Activation.Spots m p} {s : Pointers E p} {d : Road m}
    {G : Tree B} {z : Fin m}


@[macro_inline] def prepare {u : Code A Flag} (e : EC u c 0) : EC u c 1 where
  run h y := Online.tick (e.run h y) 16384
  ok := by
    intro K _ _ N h x y hx
    exact (e.ok h hx).tick
  same h g y := ⟨(e.same h g y).1,congrArg (·+16384) (e.same h g y).2⟩

@[macro_inline] def test {r : Bank A (Line m) (Fin n)}
    (ha : ∀ i, EC (a i ()) c w) (hr : ∀ i j, EC (r i j) c b)
    (hc : 24+b+w ≤ c) (i j : Line m) (k : Fin n) :
    EC (Challenge.minorTest a r i j k) c 1 :=
  prepare (Reader.nonzero (((ha i).mul (hr j k) (by omega)).sub
    ((hr i k).mul (ha j) (by omega)) (by omega)) (by omega))

@[macro_inline] def run {r : Bank A (Line m) (Fin n)}
    (ha : ∀ i, EC (a i ()) c w) (hr : ∀ i j, EC (r i j) c b)
    (hc : 24+b+w ≤ c) (i : Line m) (t : Fin k → Fin m) :
    Marks (Challenge.sweep i a r t) id c 1 :=
  Search.ordered (fun j => test ha hr hc i (t j.1,j.2.1) j.2.2) (by omega)

@[macro_inline] def sweep (ha : ∀ i, EC (a i ()) c w) (q : Activation.Inlet f r c b)
    (hc : 24+b+w ≤ c) (i : Line m) (hd : d.Fits B) :
    Marks (Challenge.sweep i a (Rebuild.arrange f r) (Component.points B)) id c 1 :=
  Eq.mp (hd.transport fun _ v => Marks (Challenge.sweep i a (Rebuild.arrange f r) v) id c 1)
    (Eq.mp (Activation.Inlet.identify (g:=q.columns) (h:=fun i j =>
      Rebuild.arrange f r i (Fin.cast q.count j))
      (P:=fun _ _ t => Marks (Challenge.sweep i a t d.point) id c 1)
      q.count q.spec (fun _ _ => rfl))
      (run ha q.read hc i d.point))

@[macro_inline] def scan (ha : ∀ i, EC (a i ()) c w) (q : Activation.Inlet f r c b)
    (hc : 24+b+w ≤ c) (i : Line m) (hd : d.Fits B) :
    Marks (Challenge.scan B i a f r) (Option.map (Challenge.decode B f)) c 3 := by
  unfold Challenge.scan
  exact (sweep ha q hc i hd).chain
    (g:=fun t => Flow.label (t.map (Challenge.decode B f)))
    (see:=Option.map (Challenge.decode B f)) (b':=1)
    (fun t => Marks.atom t rfl le_rfl)

end Screening
end Rank2.UniformForest
