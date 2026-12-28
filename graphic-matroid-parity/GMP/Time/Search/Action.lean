import GMP.Time.Search.Prepare

/-!
# The three forms of a successful mutation

The constructor of a mutation identifies its executable plan, roll
domain, search flags and exact semantic successor. It uses only the
information available at the current operation. Hits are handled
separately and have no mutation.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Routes

variable {n m k : ℕ} {x y g : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m} {f : Fork (Node n m)}
  {p : Blend.Stamps} {q : Guide} {r : Found} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool}

theorem bank (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) : (config A s).Bank :=
  Reverse.setup_bank (Nat.le_add_right _ _)

theorem roots_once (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) :
    (config A s).roots.Nodup := (initial_ok A s).1.1.good.nodup 0

theorem ready (h : valid A s t) : (config A s).ChartSource t :=
  ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h.2⟩

theorem visible (h : valid A s t) : Visible t := by
  obtain ⟨_,hist⟩ := h.1.2.2.2
  exact (Visible.history (bank A s) (roots_once A s) hist).1

theorem quiet (h : valid A s t) : t.Quiet := by
  obtain ⟨_,hist⟩ := h.1.2.2.2
  exact Climb.quiet hist

inductive Action (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (k : ℕ) (x y : Node n m) :
    State (Node n m) Bit → Change.Plan → List (Node n m) → (Node n m → Bool) → Prop
  | discover (h : Physical.Discovery (config A s) t k x y) (both : Bool) :
      Action A s t k x y ((config A s).discover t k x y both) (lowerPlan A s t k x y both)
        (Roll.Lower.labels (config A s) t x y both) (Roll.Lower.live (config A s) y)
  | reuse {f : Fork (Node n m)} (scan : (config A s).MergeScan t k x y)
      (found : t.fork x y = some f) (diff : f.left ≠ f.right) :
      Action A s t k x y ((config A s).reuse t k x y f) (reusePlan t k x y f)
        (batch (config A s) t f) (Roll.Upper.active 0 0)
  | insert {f : Fork (Node n m)} {g : Node n m}
      (scan : (config A s).MergeScan t k x y) (found : t.fork x y = some f)
      (arm : (config A s).NewArm t f g) :
      Action A s t k x y ((config A s).insertArm t k x y f ((config A s).step t f g))
        (insertPlan A s t k x y f g)
        (batch (config A s) t f ++ [((config A s).step t f g).tip])
        (Roll.Upper.active (num g) (num ((config A s).step t f g).tip))

namespace Action

variable (a : Action A s t k x y w d xs live)
include a

theorem roster (ok : valid A s t) : Roll.Roster (config A s) t w xs live := by
  cases a with
  | discover h both => exact Roll.Lower.roster h (Roll.Lower.mate_ne h) both
  | reuse h found diff => exact Roll.Upper.reuse_roster (bank A s) h found (quiet ok) diff
  | insert h found arm => exact Roll.Upper.insert_roster (bank A s) h found (quiet ok) arm

theorem diagram (ok : valid A s t) : Diagram t w d.route := by
  cases a with
  | discover h both =>
    exact Diagram.discover h ((bank A s).beforeChart.table _ ⟨ready ok,ok.2.2.1.tracked.table⟩) both
  | reuse h found _ => exact Diagram.reuse h found
  | insert h found arm => exact Diagram.insert h found arm

theorem sources (h : q.Models t) : Roll.Sources t d.route xs q.parent := by
  cases a with
  | discover _ both => exact Roll.Lower.sources A s t x y both _
  | reuse scan found _ => exact Roll.Upper.sources_batch h (entrances (bank A s) scan found) _ _
  | insert scan found _ => exact Roll.Upper.sources_insert h (entrances (bank A s) scan found) _ _ _ rfl

theorem positive : 0 < xs.length := by
  cases a with
  | discover _ both => cases both <;> simp [Roll.Lower.labels]
  | insert => simp
  | @reuse f scan found diff =>
    have route := (scan.found (bank A s) found).1
    have e := entrances (bank A s) scan found
    have sep : t.block x ≠ t.block y := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sep,_⟩ := scan
      simpa [Config.model,Config.interface] using sep
    by_contra! h
    have empty : batch (config A s) t f = [] := List.length_eq_zero_iff.mp (by omega)
    have only (z) (hz : f.inside t z = true) : t.block z = t.block f.left := by
      rcases e.inside.mp hz with h|h
      · exact h.2
      have hit := (mem_batch (c := config A s)).mpr h
      rw [empty] at hit
      contradiction
    exact sep ((only _ route.left).trans (only _ (route.right (t.fork_spec found).1 diff)).symm)

theorem label_growth (ok : valid A s t) :
    (labels w).card = (labels t).card + xs.length := (a.roster ok).length (a.diagram ok)

theorem callInfo : d.round = k ∧ d.x = num x ∧ d.y = num y := by
  cases a <;> exact ⟨rfl,rfl,rfl⟩

end Action
end GMP.Search.Change
