import NR15.Control.Execute
import NR15.Root.HighMotion
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Summit

open NR53 NR15.Digit NR15.Root NR15.Control Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}

abbrev Past (t : Stage F) := Cost.High t.array.matrix t.charge t.first
def Clear (t : Stage F) (u : t.Snapshot) :=
  u = reduced u.chosen u.live u.dual ∧ Clean t.array.matrix t.charge u.dual u.chosen u.live
def Visit (t : Stage F) (u : t.Snapshot) (g : ℕ) (v : t.Snapshot) (m : List ℕ)
    (ds : List (Selection t.pairs)) :=
  Rounds t.array.matrix t.charge u.dual u.chosen u.live g v.chosen v.live m ds ∧
    ∃ ρ, u.dual.Respects v.live ρ ∧ (u.dual.fold ρ).Simple v.live ∧
      v = reduced v.chosen v.live (u.dual.fold ρ)

theorem Visit.clear_first (a : Visit t t.first 1 v l ds) :
    Clear t v ∧ Past t v (markBill t.first.chosen v.chosen) l ∧
    (markBill t.first.chosen v.chosen).added + (markBill t.first.chosen v.chosen).removed =
      lengths ds := by
  obtain ⟨x,ρ,e,q,k⟩ := a
  have w := t.prepared
  obtain ⟨d,y,p⟩ := begin_clean (B:=t.first.chosen) (S:=t.first.live)
    (c:=t.charge) w.valid w.coherent w.nested w.enough x e q
  have f : v.dual = t.first.dual.fold ρ := congrArg Snapshot.dual k
  refine ⟨⟨by rw [f];exact k,by rw [f];exact d⟩,?_,p⟩
  exact (congrArg (fun x => Past t x (markBill t.first.chosen v.chosen) l) k).mpr y

structure Shift (t : Stage F) (u z : t.Snapshot) (g : ℕ) : Prop where
  pos : 0 < g
  le : g ≤ t.rows
  advance : ∀ {v c l m ds}, Clear t u → Past t u c l → Visit t z g v m ds →
    Clear t v ∧ ∃ b, Past t v (c.append b) (l++m) ∧
      0 < b.area+b.special ∧ b.added+b.removed = lengths ds

theorem whole (h : Feasible t.array.matrix (markedCost t.charge u.chosen)
    u.dual u.chosen u.live) (a : Root.Rounds t.array.matrix t.charge u.dual u.chosen u.live
    t.rows v.chosen v.live m ds) :
    m = [t.rows] ∧ lengths ds = (markBill u.chosen v.chosen).added +
      (markBill u.chosen v.chosen).removed ∧ ∃ k, Capped t.array.matrix (markedCost t.charge u.chosen) u.dual
      u.chosen u.live v.chosen v.live t.rows k := by
  cases a with
  | last x _ => exact ⟨rfl,by rw [markBill.total];rfl,_,x⟩
  | more x _ =>
    have : 2*t.rows ≤ t.rows := (x.gain h).2.2
    have := t.bounds.2.1
    omega

end NR15.Summit
