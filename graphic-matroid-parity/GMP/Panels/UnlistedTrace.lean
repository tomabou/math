import GMP.Panels.Unlisted
import GMP.Panels.VirtualSignal

namespace GMP.Panels

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

namespace Unlisted

variable {V : Type} [Fintype V] [DecidableEq V]
  {c : Config V} {s t : State V Bit} {k : ℕ} {x y : V}

theorem grow (h : Unlisted s) (loc : c.Locations s) (d : Physical.Discovery c s k x y)
    (flag : Bool) : Unlisted (c.discover s k x y flag) := by
  have off := (d.line.fresh (c.mate y) (.inr rfl)).2
  cases flag
  · exact (h.prepare c x y).lower c _ _ _ off
  have free : ¬s.Listed (c.make s x y (c.pair y)).tip := by
    rintro ⟨p,hit⟩
    have small := (loc.slots p _ hit).1
    exact Bool.noConfusion ((d.space.spare _).symm.trans small)
  have diff : c.mate y ≠ (c.make s x y (c.pair y)).tip := by
    intro eq
    exact Bool.noConfusion (d.mate.symm.trans ((congrArg c.real eq).trans (d.space.dummy _)))
  have u := (h.prepare c x y).pivot (d := c.make s x y (c.pair y)) free
  rw [discover,ite_eq_left rfl,instant]
  apply join
  apply u.lower
  simp only [State.pivot,Config.prepare,off,Bool.false_or]
  exact beq_eq_false_iff_ne.mpr diff

theorem change (h : Unlisted s) (bank : c.Bank)
    (move : c.model.Mutation c.ChartSource s k t) : Unlisted t := by
  have good := move.ready.good
  have p := good.2.2.1
  have pre : c.BeforeStep (F := Bit) c.ChartSource := bank.beforeChart
  have loc := pre.table s ⟨good,p.tracked.table⟩
  have sp := pre.space s good
  cases move with
  | @grow i j x y _ _ _ slot inp unseen edge =>
    have found := Physical.Discovery.of_scan loc.toCore sp slot inp unseen edge
    exact h.grow good.1.1.places found (c.model.edge s x (c.mate y))
  | @blossom l i j x y scan kh hh hi hj high low edge sep same =>
    obtain ⟨f,found,r,branch⟩ := (pre.shape scan kh hh hi hj high low edge sep same).found
    change Unlisted (c.merge s k x y)
    by_cases eq : f.left = f.right
    · obtain ⟨g,m⟩ := branch eq
      rw [m.merge found,insertArm]
      have free : ¬s.Listed (c.step s f g).tip := by
        rintro ⟨p,hit⟩
        have small := (good.1.1.places.slots p _ hit).1
        exact Bool.noConfusion ((sp.spare _).symm.trans small)
      exact ((h.pivot (d := c.step s f g) free).install c f _ _).join _ _ _ _
    rw [reuse_eq eq found,reuse]
    exact (h.install c f _ _).join _ _ _ _

theorem trace (bank : c.Bank) {A : V → V → Bit} {l : ℕ}
    (tr : c.Changes c.ChartSource (c.start A) l s) : Unlisted s := by
  induction tr with
  | refl => simp [Unlisted,Config.start]
  | next prev move ih => exact ih.change bank move

end Unlisted

namespace FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

theorem unlisted (h : FrozenChart G s t k a) : Unlisted t := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  exact Unlisted.trace (setup_bank (Nat.le_add_right _ _)) tr

theorem untipped (scan : t.Listed x) : ¬h.isTip x := by
  rintro ⟨e,m,rfl⟩
  exact (h.unlisted _ m).2 scan

end FrozenChart
end GMP.Panels
