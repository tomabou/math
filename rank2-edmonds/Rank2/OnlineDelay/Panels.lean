import Rank2.OnlineDelay.Indices
import Rank2.OnlineDelay.Pull
import Rank2.Online.Meter

/-!
Lower bounds paid by mandatory source reads prior to any test of the
selected minor. These hold even on paths that later stop early.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Delay Internal

variable {I J T U V : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype U] [Fintype V]
    {A : Wire} {n p m b s a d : ℕ}

theorem panel_floor (o : View A I J T) (q : MM.Product U V T) (r : U → I) (l : V → J) :
    AtLeast (o.showAt q r l) (Fintype.card U + Fintype.card T) := by
  have hu : AtLeast (View.cut o.old r l) (Fintype.card U) := AtLeast.tab _
  have ht : AtLeast (View.cut o.row id l) (Fintype.card T) := AtLeast.tab _
  unfold View.showAt Code.call
  apply AtLeast.weaken (AtLeast.seq (AtLeast.pair hu (AtLeast.seq (AtLeast.pair (AtLeast.none _) ht)
    (AtLeast.none _))) (AtLeast.none _))
  omega

theorem cols_floor [Address I] [Address V] (q : Kernel) (g : ℕ → ℕ)
    (o : View A I J (Line a)) (l : V → J) :
    AtLeast (cols q g o l) (Fintype.card I + 2*a) := by
  unfold cols
  apply AtLeast.weaken (panel_floor o _ id l)
  rw [line_size]
  omega

theorem rows_floor [Address U] [Address J] (q : Kernel) (g : ℕ → ℕ)
    (o : View A I J (Line a)) (r : U → I) :
    AtLeast (rows q g o r) (Fintype.card U + 2*a) := by
  unfold rows
  apply AtLeast.weaken (panel_floor o _ r id)
  rw [line_size]
  omega

def preload (m n s a : ℕ) := n+2*m+4*s+2*a

theorem load_floor (q : Kernel) (n p a d : ℕ) (σ : Fin s ↪ Fin m) :
    AtLeast (load q n p a d σ) (preload m n s a) := by
  let f := Bundle.atLine σ
  let r := fun _ : ℕ => steps d s
  apply AtLeast.weaken (AtLeast.pair (cols_floor q r (View.left m n p a) f)
    (AtLeast.pair (cols_floor q r (View.core m n p a) f)
      (AtLeast.pair (rows_floor q r (View.core m n p a) f)
       (rows_floor q r (View.right m n p a) f))))
  simp only [preload,Fintype.card_fin,line_size]
  omega

theorem matrix_floor [Address I] [Address J] (q : Kernel) (b s : ℕ)
    (o : View A I J (Line a)) :
    AtLeast (matrix q b s o) (Fintype.card I + 2*a) := by
  unfold matrix
  apply AtLeast.weaken (panel_floor o _ id id)
  rw [line_size]
  omega

theorem total_floor (q : Kernel) (m n p b s a : ℕ) :
    AtLeast (total q m n p b s a) (preload m n 0 a) := by
  apply AtLeast.weaken (AtLeast.pair (matrix_floor q b s (View.left m n p a))
    (AtLeast.pair (matrix_floor q b s (View.core m n p a))
    (matrix_floor q b s (View.right m n p a))))
  simp only [preload,Fintype.card_fin,line_size]
  omega

end Rank2.OnlineDelay

