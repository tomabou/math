import Rank2.Internal.Alignment
import Rank2.Stage

/-! The compressed connected scalar stage. A tree is supplied by its
parent map. A negative local certificate is returned at a displacement
on which the same tree is still usable. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Run Pencil Transfer Polynomial
open Forest (Tree)
open Bridge

abbrev Instance (m : ℕ) : Wire :=
  Both (Mat Unit (Line m)) (Both (Mat (Line m) (Line m)) (Mat (Line m) Unit))

abbrev Parents (m : ℕ) := Table (Fin m) (Addr (Fin m))
abbrev Input (d m : ℕ) := Both (Point d) (Both (Parents m) (Instance m))
abbrev Solver (d m : ℕ) := Code (Input d m) (Both Flag (Point m))

variable {d m w : ℕ} {K : Type} [Field K]

def Result (T : Tree (Support.all m)) (B : Mid m K) (b : Right m K)
    (f : Bool) (x : Fin m → K) : Prop :=
  (f = false ∧ Vanishes (T.predicted B b) B b (Support.all m) 0) ∨
  (f = true ∧ Answer T B b x)

theorem Result.iff_vanishes {T : Tree (Support.all m)} {B : Mid m K} {b : Right m K}
    {f : Bool} {x : Fin m → K} (h : Result T B b f x) (hs : Safe T B b) :
    f = false ↔ Vanishes (T.predicted B b) B b (Support.all m) 0 := by
  rcases h with ⟨e,hv⟩ | ⟨e,ha⟩
  · exact iff_of_true e hv
  · rw [e]; exact iff_of_false (by decide) (ha.certifies hs 0)

def Correct (q : Solver d m) (w : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (c h : ℕ)
    (z : Fin d → K) (T : Tree (Support.all m))
    (a : Left m K) (B : Mid m K) (b : Right m K),
    Stage.Alphabet g c z → Small g h a → Small g h B → Small g h b →
    a = T.predicted B b → Safe T B b →
    ∃ f x, Meets (q.run (height g) (z,T.parent,a,B,b)) (f,x) w (P.eval (c+h+d+m)) ∧
      Stage.Bounded g (4*c+20) x ∧ Result T B b f x

def Speed (ε : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, c * width m ^ 2 ≤ d → ∃ (q : Solver d m) (w : ℕ),
      Correct q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)

end Rank2.Internal
