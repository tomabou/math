import NR53.ReserveRunCost
import NR53.BundleReachCover
import NR53.CueSource

/-! Keep only legitimate axes using a scalar comparison at each record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Cue
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}

def test (n i : ℕ) := if decide (i < n) then 1 else 0
def restrictTo (n : ℕ) (d : Ids) := (sweep d (test n)).2

theorem restrict_occurs : occurs (restrictTo n d) i ↔ occurs d i ∧ i < n := by
  simp [restrictTo,sweep_occurs,test]

theorem restrict_size (n : ℕ) (d : Ids) : (restrictTo n d).1 ≤ d.1 := sweep_length

theorem paid_restrict {x : I → X} {N : I → ℕ} {D : I → Ids}
    (h : Budget T) (g : Paid F x N T) (d : Paid F x D T)
    (l : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => restrictTo (N i) (D i)) T := by
  let a := fun j : I × ℕ => ((N j.1,D j.1),j.2)
  have r := Fixed.var (F:=F) (X:=(ℕ × Ids) × ℕ)
  have c : Fixed F (fun x : (ℕ × Ids) × ℕ => test x.1.1 x.2) :=
    (r.snd.lt r.fst.fst).branch (.num 1) (.num 0)
  have e := paid_sweep (x:=fun i => (N i,D i)) (f:=fun j => test (N j))
    h (U:=fun _ => 1) (fun _ => le_rfl) (D:=D) Paid.input.snd
    (fun i => by rw [mul_one];exact l i) (c.paid a (fun _ => le_rfl))
  exact (g.pair d).seq e.snd

end NR53.Reserve.Cue
