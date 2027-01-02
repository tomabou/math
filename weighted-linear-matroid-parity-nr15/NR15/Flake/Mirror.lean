import NR15.Frost.Transfer
import NR15.Chain.Pay
import NR15.Frost.Cast
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flake


open NR53 NR53.Front NR15.Frost NR15.Ridge NR15.Mouth
variable {F : Type} [Field F] [DecidableEq F] {n u b t k l m d i j H N D : ℕ}
  {z z' w w' : Cabinet F} {v v' : Glass F} {s s' : Guide F} {p : Scale}
  {h h' : Pile F} {f : Mem Bool} {r : Bool} {α : Mem ℕ} {π : Mem ℤ} {A B : Grid F}
  {δ T : ℝ}


theorem ends (g : Shade k h h') (j) :
    (h.2.2 j).2.2.2.2 = (h'.2.2 j).2.2.2.2 :=
  congrArg (fun q => q.2.2.2.2) (g.cell _)

theorem cash (g : Shade k h h') (p : ℤ) :
    h.cash i j p = h'.cash i j p := by
  simp only [Pile.cash,Pile.prefixAt,g.depth,g.length,ends g]

theorem leaves (e : Snapshot z z') : Journal.leaves n z = Journal.leaves n z' := by
  have p : z.1.1.1.1.2.1 = z'.1.1.1.1.2.1 := e.pin
  simp only [Journal.leaves,e.bill,p,cash (e.dark _)]

structure Mirror (v v' : Glass F) : Prop where
  dims : v.1.1 = v'.1.1
  kept : v.2.2 = v'.2.2
  tip : topID v = topID v'
  val : topVal v = topVal v'
  save : ∀ i, Crown.cached (v.2.1 i) = Crown.cached (v'.2.1 i)

theorem mirror (n) (e : Snapshot z z') (α) :
    Mirror (Journal.showGlass n z α) (Journal.showGlass n z' α) := by
  have p : z.1.1.1.1.2.1 = z'.1.1.1.1.2.1 := e.pin
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp only [Journal.showGlass,glass,Journal.depth,(e.dark _).depth]
  · funext i d
    have q (j) : ((z.2 i).2.2 j).2.1 = ((z'.2 i).2.2 j).2.1 :=
      congrArg (fun a => a.2.1) ((e.dark i).cell j)
    simp only [Journal.showGlass,glass,topID,p,cell,(e.dark i).depth,q];rfl
  · funext i d
    have q (j) : ((z.2 i).2.2 j).2.2.1 = ((z'.2 i).2.2 j).2.2.1 :=
      congrArg (fun a => a.2.2.1) ((e.dark i).cell j)
    simp only [Journal.showGlass,glass,topVal,cell,(e.dark i).depth,q]
  · intro i;funext d
    simp only [Journal.showGlass,glass,Crown.cached,cell,(e.dark i).depth,ends (e.dark i)]


end NR15.Flake
