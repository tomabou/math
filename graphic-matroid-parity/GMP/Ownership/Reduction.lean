import GMP.Ownership.Stops
import GMP.Compact.Program

/-!
# Live arrays in simplification and mask restoration

The Flat plans contain executable syntax and a proof relating it to a
specified function. Two combinators reindex this proof. Their typing
laws below check the underlying syntax before moving on to the
particular counting passes, label selection and renumbering.
-/

namespace GMP.Execution.Ownership.Wrappers
open GMP.Screen GMP.Flat GMP.Reduction.ArrayCode Stops

abbrev indices : Layout K (Array ℕ) := .table .index
abbrev cells : Layout K Cells := .pair indices indices
abbrev saved : Layout K Compact.Saved := .pair indices graph

private theorem reindex {X Y : Type} {a b : X → Cost.Run Y}
    {e : Plan K a = Plan K b} {p : Plan K b} (h : a = b) :
    (Eq.mpr e p).code = p.code := by
  subst b
  rfl

/-- The iteration keeps the environment and the work storage separate. -/
theorem carried {E S : Type} {n : E → ℕ} {body : ℕ → E → S → Cost.Run S}
    {v : Borrow K n}
    {h : Plan K (fun z : ℕ × E × S => keep z.2.1 (body z.1 z.2.1 z.2.2))}
    {a : Layout K (E × S)}
    (length : ViewAt (.comp (.fst .arg) v.view) a .index)
    (step : Typed h.code (.pair .index a) a) :
    Typed (planLoop (body := body) v h).code a a := by
  have eq : (planLoop (body := body) v h).code =
      Code.loop (.comp (.fst .arg) v.view) h.code := by
    unfold planLoop
    dsimp only
    apply reindex
    exact funext fun z => (carry_loop body (n z.1) z.1 z.2).symm
  rw [eq]
  exact .loop length step

/-- Both outcomes preserve the same output layout. -/
theorem fork {X E S : Type} {b : X → Cost.Run Bool} {e : X → E}
    {y z : X → Cost.Run S}
    {hb : Formula K b} {hy : Plan K (fun x => keep (e x) (y x))}
    {hz : Plan K (fun x => keep (e x) (z x))}
    {i : Layout K X} {o : Layout K (E × S)}
    (test : Reads hb.term i) (left : Typed hy.code i o) (right : Typed hz.code i o) :
    Typed (saveBranch (e := e) (y := y) (z := z) hb hy hz).code i o := by
  have eq : (saveBranch (e := e) (y := y) (z := z) hb hy hz).code =
      Code.branch hb.term hy.code hz.code := by
    unfold saveBranch
    dsimp only
    apply reindex
    funext x
    unfold Cost.branch
    cases (b x).1 <;> rfl
  rw [eq]
  exact .branch test left right

local macro "checkPlan" : tactic =>
  `(tactic| with_unfolding_all repeat' first | constructor | apply carried | apply fork | assumption)

theorem gate : Reads Compact.gate saved := by checkPlan
theorem zeros : Typed Compact.zeros saved indices := by checkPlan
theorem convert : Typed Compact.convert bits indices := by checkPlan
theorem lift : Typed Compact.lift cells indices := by checkPlan
theorem out : Typed Compact.out indices bits := by checkPlan

private abbrev edge : Layout K Edge := .pair .index .index
private abbrev key : Layout K Pair := .pair edge edge

private theorem reorder {f : Pair → ℕ} {h : Borrow K f}
    (v : ViewAt h.view key .index) :
    Typed (planReorder h).code (.pair graph indices) (.pair graph indices) := by
  checkPlan

private theorem identityPass :
    Typed (planIdentity (F := K) (a := fun x : GMP.Input => x.2) (.snd .arg)).code
      graph (.pair graph indices) := by
  checkPlan

private theorem order :
    Typed (planOrder (F := K)).code graph (.pair graph indices) := by
  refine .pipe identityPass (.pipe (reorder ?_) (.pipe (reorder ?_)
    (.pipe (reorder ?_) (reorder ?_))))
  all_goals checkPlan

private theorem flagLabels :
    Typed (planFlagLabels (F := K)).code (.pair graph indices) (.pair graph indices) := by
  checkPlan

private theorem vertices :
    Typed (planVertices (F := K)).code (.pair graph indices)
      (.pair (.pair graph indices) indices) := by
  checkPlan

private theorem flags :
    Typed (planFlags (F := K)).code graph (.pair graph cells) :=
  .pipe (.pipe order flagLabels) (.output vertices .assoc)

private abbrev numbers : Layout K Numbers := .pair .index cells
private abbrev tables : Layout K Tables := .pair numbers numbers

private theorem numbered :
    Typed (planNumbered (F := K)).code cells tables := by
  checkPlan

private theorem renamed :
    Typed (planGraph (F := K)).code (.pair graph tables) saved := by
  checkPlan

/-- The output keeps the representative-label array next to the new graph. -/
theorem pack : Typed Compact.pack graph saved :=
  .pipe (.pipe flags (.frame numbered)) renamed

/-- The representative labels are inaccessible to the inner program. -/
theorem restore {p : GraphicCode} (h : Typed p graph bits) :
    Typed (.branch Compact.gate Compact.zeros
      (.pipe (.frame (.pipe p Compact.convert)) Compact.lift)) saved indices :=
  .branch gate zeros (.pipe (.frame (.pipe h convert)) lift)

/-- The reduction can surround any continuation of the graph interface. -/
theorem wrapper {p : GraphicCode} (h : Typed p graph bits) :
    Typed (Compact.wrapper p) graph bits :=
  .pipe (.pipe pack (restore h)) out

theorem compact (L : ℕ) {p : GraphicCode} (h : Typed p graph bits) :
    Typed (Compact.algorithm L p) graph bits :=
  wrapper (Stops.compile L h)

end GMP.Execution.Ownership.Wrappers

