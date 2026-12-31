import Rank2.Forest.Coupled

/-! Convert the computed labels directly into a row bank. The masks
specify the finite source type selected for the next elimination. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


namespace Epoch.RowDirectory
open Internal Space Meso Meso.Delay

variable {m n d p : ℕ} {A : Wire} {s : Lane m p} {e : Departure s} {D : Swing e}

def Sets.read (R : Sets D) (r : Link A e d n) (z : Code A (Swing.Duo m)) :
    Bank A R.Rows (Line m) :=
  let a := Code.get r.old.old
  let y := Code.seq z .fst
  let v := Code.seq z .snd
  let w := Code.get (Swing.wMap r)
  Sum.elim (Forecast.project s.Y.cover w y)
    (Sum.elim (fun i => a (i.1.val,i.2))
    (Sum.elim (fun i => Contribution.unit A (i.1.val,i.2))
    (Sum.elim (fun i => a (i.1.val,i.2))
    (Sum.elim (fun i => a (s.origin.forest.inPivot i.val))
    (Sum.elim (fun i => Contribution.look s.Y y i.val)
      (fun i => Contribution.look D.Z v i.val))))))

def Sets.extend (R : Sets D) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (z : Code A (Swing.Duo m)) : Flow A (Extended s.I (Line m)) :=
  f.fill j s.e (Code.get r.old.main) (R.read r z)

theorem extend_required (D : Swing e) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (z : Code A (Swing.Duo m)) :
    (required D).extend r f j z =
    f.fill j s.e (Code.get r.old.main) (Swing.incoming D r z) := rfl

end Epoch.RowDirectory
end Rank2.Forest
