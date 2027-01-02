import NR53.FastMaximum

/-! W.5 and W.7 at the first tie. This includes computing the two pivot legs and producing the equality table. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Legs
open Ordinary Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {e : ℕ}

def initialPeak (x : Data F) := Route.maximum (firstInput x)

theorem initial_correct (x : Data F) (D : Prices x.1.rows e) (pos : 0 < x.1.rows)
    (eq : ∀ i, D.price i = x.2 i.val) (w : Weak x.1.matrix x.1.weight D) :
    MaxTie x.1.matrix x.1.weight D ∅ univ (x.1.decode (initialPeak x).1)
      (singles (x.1,initialPeak x)) := by
  have t := Route.maximum_spec (x:=firstInput x) pos
  exact first_max x D pos eq w t.1 t.2

theorem paid_initial {δ : ℝ} (h : 0 < δ) (x : I → Data F) (b : ∀ i, 0 < (x i).1.rows) :
    Paid F x (fun i => initialPeak (x i)) (fun i => Route.timeAt (5/3+δ) (x i).1) := by
  have a : Paid F x (fun i => firstInput (x i)) (fun i => Route.timeAt (5/3+δ) (x i).1) := by
    apply (paid_first x).grow 2
    intro i
    have g := Route.raw_cover h (b i)
    unfold time;push_cast at g ⊢;exact g
  exact a.seq (Route.paid_maximum h (fun i => firstInput (x i)) b)

end NR53.Legs
