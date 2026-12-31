import Rank2.Forest.ThinSolver

/-! A continuation receives the selected column embedding only after a
charged search for nonzero entries in each row of the rectangular inverse. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Thin
open Elim Code Run

variable {I J K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {A B : Wire} {g : Gauge K} {x : A K} {n w H h u v b : ℕ}
    {M : Matrix I J K} {m : Code A (Mat I J)} {p : Solve I J} {R : B K → Prop}

abbrev Observe (A B : Wire) (I J : Type) :=
  (r : ℕ) → (Fin r ↪ J) → Code (Both A (Answer I J)) B

def inspect (p : Solve I J) (m : Code A (Mat I J)) (k : Observe A B I J) :=
  Code.keep (.seq m p) (Position.applyTo entries fun U => k _ (embedding U))

def inspectW (i j w : ℕ) := w+8*(j*i)
def inspectH (n H h : ℕ) := max h (limit n h H)

theorem inspect_runs {k : Observe A B I J} (hp : Gauss p w n H) (hm : Expr g m x M u h)
    (hk : ∀ r (q : Fin r ↪ J) P (f : Fin r ↪ I), Pinned M P f q →
      Runs g (k r q) (x,r,P) R v b) :
    Runs g (inspect p m k) x R
      (u + inspectW (Fintype.card I) (Fintype.card J) w + v) (max (inspectH n H h) b) := by
  obtain ⟨r,P,hr,hv⟩ := hp K g h M hm.2
  obtain ⟨f,hf⟩ := pin_static hv (actual_pattern P)
  have he : (nonzero (actualFlags P)).card = r := by
    obtain ⟨a,c,hc⟩ := hv
    exact nonzero_size hc (actual_pattern P)
  subst r
  have hy := Position.apply_runs (k := fun U => k _ (embedding U))
    (entries_meets x _ P g) (hk _ _ P f hf)
  exact (Runs.after (seq_meets hm.1 hr) hy).weaken (by unfold inspectW; omega)
    (by unfold inspectH; omega)

theorem inspect_hits {k : Observe A B I J} (hp : Gauss p w n H) (hm : Expr g m x M u h)
    (hk : ∀ r (q : Fin r ↪ J) s P, r ≤ Fintype.card I → Space.Hits M q →
      Runs g (k r q) (x,s,P) R v b) :
    Runs g (inspect p m k) x R
      (u + inspectW (Fintype.card I) (Fintype.card J) w + v) (max (inspectH n H h) b) := by
  refine inspect_runs hp hm ?_
  intro r q P f hf
  exact hk r q r P (by simpa using Fintype.card_le_of_embedding f) (Space.pivot_hits hf)

end Rank2.Forest.Thin
