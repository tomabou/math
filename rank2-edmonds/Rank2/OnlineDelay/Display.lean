import Rank2.OnlineDelay.Build
import Rank2.OnlineDelay.Gather
import Rank2.OnlineDelay.Execution
import Rank2.OnlineDelay.Entry

/-! A component is passed as an interval in the saved occurrence
array. Its length and its k-th vertex are obtained by direct address
calculation, without a scan of the ambient mask. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Circuit Meso Meso.Delay
variable {m n p a s t : ℕ}

def sheetEC (σ : Fin s ↪ Fin m) (n p a : ℕ) :
    EC (Delay.sheet σ n p a) 65536 4 := by
  unfold Delay.sheet Code.matrix
  refine EC.tab (a:=8) (fun i => EC.tab (a:=1) (fun j => ?_) ?_) ?_
  · rcases j with j|j|(_|_) <;> emit_ec
  · change 1+7+1 ≤ 65536;decide
  change 8+3+1 ≤ 65536;decide

def displayEC (q : Kernel) (n p a d : ℕ) (σ : Fin s ↪ Fin m) :
    EC (display σ (load q n p a d σ)) 65536 22528 :=
  (EC.keep (.seq .fst (loadEC q n p a d σ))
    (.pair (.seq .snd (.seq .snd .fst)) (sheetEC σ n p a))).up (by decide)

theorem shiftAxes {x : Fin s ↪ Fin m} {y : Fin t ↪ Fin m}
    (h : s=t) (hx : ∀ j, x j = y (Fin.cast h j))
    (P : ∀ i : ℕ, (Fin i ↪ Fin m) → Type 1) : P s x = P t y := by
  subst t
  have ht : x = y := Function.Embedding.ext hx
  rw [ht]

open UniformForest in
def screens (q : Kernel) (m n p d a : ℕ) :
    Display (access q m n p d a) 65536 22528 where
  atMask r B hr :=
    Eq.mp (shiftAxes (x:=r.valid.embedding r.bucket) (y:=Component.points B.spec)
      hr.card hr.atIndex
      (fun _ σ => EC (display σ (load q n p a d σ)) 65536 22528))
      (displayEC q n p a d (r.valid.embedding r.bucket))

def reader (m n p a : ℕ) : UniformForest.Reader (Delay.base m n p a) 65536 22528 :=
  ⟨fun i => (readEC m n p a i).mono (by decide) (by decide),by decide⟩

end Rank2.OnlineDelay
