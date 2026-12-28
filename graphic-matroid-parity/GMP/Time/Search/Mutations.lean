import GMP.Time.Search.Arm
import GMP.Time.Search.Discover
import GMP.Time.Search.HI

/-!
# Realizing the physical representation on HI executions

The invariant stored in the ordered HI proof includes a complete
guarded mutation history. The next lemmas propagate our two-unit
representation on precisely that history.
-/

namespace GMP.Search.Physical

open UMP UMP.HI GMP.Graphic

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V} {s t : State V Bit}
  {x y z : V} {k m : ℕ} {M : V → V → Bit} {p : V → Code V}

/-- Old scan labels remain unchanged even across several mutations. -/
theorem history (bank : c.Bank) (a : Chart c M s p)
    (tr : c.Changes c.ChartSource s m t) : ∃ q, Advances c M s t p q := by
  induction tr with
  | refl => exact ⟨p,a,fun _ _ => rfl,fun _ e => e⟩
  | next _ step ih =>
    obtain ⟨q,u⟩ := ih
    have core := bank.beforeChart.core _ step.ready.good
    have space := bank.beforeChart.space _ step.ready.good
    cases step with
    | grow _ _ _ slot inp un edge =>
      have h := Discovery.of_scan core space slot inp un edge
      exact ⟨_,u.trans (h.advance u.chart _)⟩
    | @blossom h i j x y scan kh hh hi hj high low edge sep same =>
      exact ⟨_,u.trans (merge_advance bank
        ⟨h,i,j,scan,kh,hh,hi,hj,high,low,edge,sep,same⟩ u.chart)⟩

theorem of_history (bank : c.Bank) (h : c.History M s) : ∃ p, Chart c M s p := by
  obtain ⟨_,tr⟩ := h.2.2.2
  obtain ⟨p,a⟩ := history bank (initial c M) tr
  exact ⟨p,a.chart⟩

/-- A zero-test in the old physical chart is the actual unseen mate
test, including the case that the anchor itself is a root. -/
theorem Chart.unseen (a : Chart c M s p) (core : c.Core s)
    (lx : s.labeled x = true) (un : c.model.unseen s y = true) :
    value M (p x) (unit y) = bit s.A x y := by
  have ky : s.known y = false ∧ s.labeled y = false := by
    simpa [Config.model,Config.interface] using un
  have ne : s.block x ≠ s.block y := by
    intro eq
    have e := core.single _ ky.1 _ eq
    exact Bool.noConfusion (lx.symm.trans (e.symm ▸ ky.2))
  rw [← a.unknown _ ky.1]
  exact a.sound ne

/-- The chart is available at every valid initial or intermediate
state of the actual input model. -/
theorem on_input {n l : ℕ} {A : PairMatrix Bit n l} {u : UMP.Selection l}
    {t : State (Ordered.Input.Node n l) Bit} (h : Ordered.Input.valid A u t) :
    ∃ p, Chart (Ordered.Input.config A u) (Reverse.chartAt A u (2*l+n)) t p :=
  of_history (Reverse.setup_bank (Nat.le_add_right _ _)) h.1

theorem at_prefix {n l : ℕ} {A : PairMatrix Bit n l} {u : UMP.Selection l}
    (h : Independent A u) (k : ℕ) :
    ∃ p, Chart (Ordered.Input.config A u) (Reverse.chartAt A u (2*l+n))
      (Reverse.execute A u (2*l+n) k).1.state p :=
  on_input (Reverse.metered_input h (Nat.le_add_right _ n) k).2.2.1

end GMP.Search.Physical

