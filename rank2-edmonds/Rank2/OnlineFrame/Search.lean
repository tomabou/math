import Rank2.Forest.Branch
import Rank2.Online.Address

/-! A finite search in address order. Its continuation may read the
chosen key, including when only a short prefix was examined. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Branch
open Code Run Online
variable {I K : Type} [Fintype I] [Address I] [Field K] [DecidableEq K]
    {A B : Wire} {x : A K} {g : Gauge K} {w h v b : ℕ} {P : B K → Prop}
    {f : I → Bool} {t : I → Code A Flag} {k : Option I → Code A B}

def sorted (t : I → Code A Flag) (k : Option I → Code A B) :=
  first t k (ordered Finset.univ)

theorem sorted_runs (ht : ∀ i, Meets ((t i).run (height g) x) (f i) w h)
    (hk : ∀ i, Found f i → Runs g (k i) x P v b) :
    Runs g (sorted t k) x P (Fintype.card I*(w+1)+v) (max h b) := by
  simpa only [sorted,length_ordered,Finset.card_univ] using
    first_runs ht (fun i => hk (some i)) (ordered Finset.univ)
      (fun hn => hk none (fun i => hn i (by simp)))

end Rank2.Forest.Branch
