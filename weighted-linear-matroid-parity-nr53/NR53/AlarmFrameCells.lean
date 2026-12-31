import NR53.AlarmRead
import NR53.HeldStop

/-! A live Held frame supports each selected contact. Two address maps include the extra base axis. The owner's two scalar identifiers are compared before the physical value is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {x : I → X} {u : X → Plan} {R : I → Addr → Bool}

abbrev Routing := Mem ℕ × Mem ℕ × Mem ℕ

def routed (g : Routing) (A : Grid F) : Grid F :=
  fun j i => if g.2.2 (g.1 j) = g.2.2 (g.2.1 i) then 0 else A (g.1 j) (g.2.1 i)

def WithinBoard (u : Plan) (g : Routing) (n : ℕ) :=
  (∀ j < rows u, g.1 j < n) ∧ (∀ i < cols u, g.2.1 i < n)

variable {g : X → Routing} {A : I → Grid F} {m₀ : I → ℕ} {z : X → Held.Frame F}

theorem routed_cells (v : Fixed F g) (c : Held.Cells x m₀ m₀ A T)
    (w : ∀ i, WithinBoard (u (x i)) (g (x i)) (m₀ i)) :
    Held.Cells x (fun i => rows (u (x i))) (fun i => cols (u (x i)))
      (fun i => routed (g (x i)) (A i)) T := by
  let J := Held.Address (fun i => rows (u (x i))) (fun i => cols (u (x i)))
  let y (j : J) := (x j.1,j.2.1.val,j.2.2.val)
  let a := Fixed.var (X:=X × ℕ × ℕ) (F:=F)
  have e := a.fst.seq v
  have b := e.fst.get a.snd.fst
  have d := e.snd.fst.get a.snd.snd
  have p := ((c.pull (fun j : J => j.1)).advance (y:=y) a.fst).get b d
    (fun j => (w j.1).1 _ j.2.1.isLt) (fun j => (w j.1).2 _ j.2.2.isLt)
  have s : Budget (fun j : J => T j.1) := fun j => c.budget j.1
  have h := (e.snd.snd.get b).pair (e.snd.snd.get d)
  have f := Fixed.var (X:=(ℕ × ℕ) × F) (F:=F)
  exact ⟨c.budget,((h.paid y s).pair p).thenFixed
    ((f.fst.fst.eq f.fst.snd).by_test (Fixed.lit 0) f.snd) s⟩

theorem live_cells (v : Fixed F g) (l : Fixed F z)
    (s : ∀ i, Held.Stored (z (x i)) (m₀ i))
    (w : ∀ i, WithinBoard (u (x i)) (g (x i)) (z (x i)).1.2)
    (b : Budget T) (r : ∀ i, (m₀ i:ℝ) ≤ T i) :
    Held.Cells x (fun i => rows (u (x i))) (fun i => cols (u (x i)))
      (fun i => routed (g (x i)) (Held.now (z (x i)))) T :=
  routed_cells v (Held.frame_cells l s b r) w

end NR53.Alarm
