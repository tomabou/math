import NR53.TriggerCost

/-! The same endpoint update works for a compression step and for a
dual motion in the main phase. All changes use the original tree. -/
set_option autoImplicit false
namespace NR53.Forest
open Phase Locations Finset

def drops (t : TreeData) (g : Graph) (u : Mem ℕ) := tab 0 t.1 (fun i =>
  totalN g.1 (fun k => if g.2.2.1 k i then u k else 0))

def shift (m : ℕ) (t : TreeData) (g : Graph) (u : Mem ℕ) : TreeData :=
  (t.1,tab 0 m (fun j => t.2.1 j + u (g.2.1 j)),t.2.2.1,
    tab 0 t.1 (fun i => t.2.2.2 i - drops t g u i))

theorem shifted {m : ℕ} {t : TreeData} {G : Locations m t.1 (count t+1)}
    (d : Describes m t G) (u : Mem ℕ) :
    readTree m (shift m t (graph m t) u) =
      G.move (readTree m t) (fun k => u k.val) := by
  dsimp only [readTree,shift,move]
  congr 1
  · funext x
    rw [tab_in _ _ x.isLt,d.seat]; rfl
  · funext i
    rw [tab_in _ _ i.isLt,drops,tab_in _ _ i.isLt]
    simp only [graph,totalN,drop,toll,d.branch]
    rfl

abbrev Step := ℕ × TreeData × Graph × Mem ℕ
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {n m : I → ℕ} {t : I → TreeData} {g : I → Graph}
  {u : I → Mem ℕ} {T : I → ℝ}

theorem paid_shift (q : Square n T) (mx : ∀ i, m i ≤ n i)
    (v : ∀ i, (g i).1 < n i) (e : ∀ i, (t i).1 ≤ n i) :
    Paid F (fun i => (m i,t i,g i,u i)) (fun i => shift (m i) (t i) (g i) (u i)) T := by
  let a := fun i => (m i,t i,g i,u i)
  have h := q.budget
  have p := Paid.input (F := F) (a := a) (T := T)
  have w := Fixed.var (F := F) (X := Step)
  have z := Fixed.var (F := F) (X := (Step × ℕ) × ℕ)
  have j := z.fst.fst.snd.snd
  have test := (j.fst.snd.snd.fst.get z.snd).get z.fst.snd
  have r := w.snd.fst.fst.tableSum w.snd.snd.fst.fst
    (test.branch (j.snd.get z.snd) (.num 0)) a h (fun i => q.rect i (e i) (v i))
  have y := Fixed.var (F := F) (X := Step × ℕ)
  have b := y.fst.snd.snd
  have c := (y.fst.snd.fst.snd.fst.get y.snd).plus
    (b.snd.get (b.fst.snd.fst.get y.snd)).asInt
  have price := w.fst.payTab (.int 0) c a h (fun i => q.line i (mx i))
  have k := Fixed.var (F := F) (X := (TreeData × Mem ℕ) × ℕ)
  have l := (k.fst.fst.snd.snd.snd.get k.snd).dec (k.fst.snd.get k.snd)
  have len := (p.snd.fst.pair r).seq (Fixed.left.fst.payTab (.num 0) l _ h
    (fun i => q.line i (e i)))
  exact p.snd.fst.fst.pair (price.pair (p.snd.fst.snd.snd.fst.pair len))

end NR53.Forest

namespace NR53.Bundle
open Forest
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {T : I → ℝ} {n : I → ℕ} {x : I → Bundle F}

def moved (x : Bundle F) : Bundle F := (x.1,x.2.1,shift x.m x.2.2 x.net x.widths)

theorem moved_spec (x : Bundle F) {G : Locations x.m x.e x.v} (d : Describes x.m x.2.2 G) :
    x.moved.d = G.move x.d x.vector := shifted d _

theorem paid_moved (q : Square n T) (pos : ∀ i, 0 < (x i).m) (lim : ∀ i, (x i).cap ≤ n i) :
    Paid F x (fun i => (x i).moved) T := by
  have p := Paid.input (F := F) (a := x) (T := T)
  have g := paid_net q pos lim
  have u := paid_widths q pos lim
  have d := dims pos lim
  have t := ((fixed_m.paid x q.budget).pair (p.snd.snd.pair (g.pair u))).seq
    (paid_shift q (fun i => (d i).1.le) (fun i => (d i).2.1)
      (fun i => Nat.le_of_succ_le (d i).2.2.1.le))
  exact p.fst.pair (p.snd.fst.pair t)

end NR53.Bundle
