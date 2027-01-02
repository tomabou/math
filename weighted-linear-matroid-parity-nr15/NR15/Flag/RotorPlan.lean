import NR15.Flag.RotorNotes

/-! Package the finite transcript and its actual input grid.
The choice of forward or backward traversal is a bit of data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rotor
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

variable {x y : Reel F} {z : Params} {G : Grid F}


abbrev Job (F : Type) := Reel F × Params × Bool × Grid F
def queries (x : Reel F) := tab (x.2 0).2.2 x.1 (fun t => (x.2 t).2.2)
def plan (u : Job F) : Journal.Plan F :=
  ((queries u.1,u.2.2.1),book u.1 u.2.1,u.2.2.2)
def result (u : Job F) := Journal.execute (plan u)

theorem asked (p : t < x.1) :
    queries x t = (x.2 t).2.2 := tab_in (x.2 0).2.2 (fun t => (x.2 t).2.2) p

theorem paid_plan {A : ι → Job F}
    (t : Budget T) (u : ∀ i, ((A i).1.1:ℝ) ≤ T i) :
    Paid F A (plan ∘ A) T := by
  let g := Fixed.var (F:=F) (X:=Job F)
  let y := Fixed.var (F:=F) (X:=Job F × ℕ)
  let q := y.fst.fst.snd.get y.snd
  let m := g.fst.snd.get (Fixed.num 0)
  have z : Paid F A (fun i => Script.names (actions (A i).1)) T := g.fst.fst.payTab
    (show Fixed F (fun _ : Job F => ((0:ℕ),fun _ : ℕ => (0:ℕ))) by circuit)
    q.fst.fst.fst A t u
  have f : Paid F A (fun i => Script.flags (actions (A i).1)) T := g.fst.fst.payTab
    (show Fixed F (fun _ : Job F => fun _ : ℕ => false) by circuit)
    q.fst.fst.snd A t u
  have c : Paid F A (fun i => queries (A i).1) T := g.fst.fst.payTab
    m.snd.snd q.snd.snd A t u
  have r := g.fst.fst.payTab m.snd.fst q.snd.fst A t u
  have i := Paid.input (F:=F) (a:=A) (T:=T)
  exact (c.pair i.snd.snd.fst).pair
    ((((i.fst.fst.pair f).pair z).pair (i.snd.fst.pair r)).pair i.snd.snd.snd)

end NR15.Flag.Rotor

