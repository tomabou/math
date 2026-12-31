import Rank2.Forest.ExposureCleared
import Rank2.Internal.Sheet

/-! Compiling an entire family of one-dimensional slices of
the cleared displacement tests. The degree bound depends only
on the number of ports in this small chart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {R T : Type} [CommRing R] [CommRing T]
    {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m R} {b : Right m R} {C : Mid m R}


namespace Axis
open Polys

abbrev Variables (m : ℕ) := Fin m ⊕ (Ax m × Ax m)
abbrev Ring (m : ℕ) := MvPolynomial (Variables m) ℤ
abbrev Input (m : ℕ) := Both (Point m) (Internal.Face m)

def symbols (k : Fin m) : Variables m → PowerF (Input m)
  | .inl i => if i = k then .variableX else .fixed (.atIdx .fst i)
  | .inr (p,q) => .fixed (.get .snd p q)

def left (m : ℕ) : Left m (Ring m) :=
  Matrix.of fun _ j => MvPolynomial.X (.inr (none,some j))
def mid (m : ℕ) : Mid m (Ring m) :=
  Matrix.of fun i j => MvPolynomial.X (.inr (some i,some j))
def right (m : ℕ) : Right m (Ring m) :=
  Matrix.of fun i _ => MvPolynomial.X (.inr (some i,none))
def point (m : ℕ) (i : Fin m) : Ring m := MvPolynomial.X (.inl i)

def code (k : Fin m) (s : Slot m) : PowerF (Input m) :=
  compile (symbols k) (Slot.test (left m) (mid m) (right m) (point m) s)

variable [DecidableEq K]

theorem at_symbols (k : Fin m) (z : Fin m → K) (M : Surface m K) (t : K) (v : Variables m) :
    evaluation (A := Input m) (z,M) t (symbols k) (MvPolynomial.X v) =
      Sum.elim (Function.update z k t) (fun p => M p.1 p.2) v := by
  rw [evaluation,MvPolynomial.eval₂Hom_X']
  rcases v with i|⟨p,q⟩
  · by_cases e : i = k <;> simp [e,symbols]
  · simp [symbols]

theorem at_code (k : Fin m) (s : Slot m) (z : Fin m → K) (M : Surface m K) (t : K) :
    (code k s).atValue (z,M) t =
      Slot.test M.lhs M.mid M.rhs (Function.update z k t) s := by
  let f := evaluation (A := Input m) (z,M) t (symbols k)
  have h₁ : (left m).map f = M.lhs := by
    ext i j
    exact at_symbols k z M t (.inr (none,some j))
  have h₂ : (mid m).map f = M.mid := by
    ext i j
    exact at_symbols k z M t (.inr (some i,some j))
  have h₃ : (right m).map f = M.rhs := by
    ext i j
    exact at_symbols k z M t (.inr (some i,none))
  have h₄ : f ∘ point m = Function.update z k t := by
    funext i
    exact at_symbols k z M t (.inl i)
  rw [code,compiled,Slot.test_map,h₁,h₂,h₃,h₄]

theorem below {I : Type} [Fintype I] (f : I → ℕ) (i : I) : f i < Finset.univ.sup f + 1 :=
  Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ i))

def degree (m : ℕ) :=
  Finset.univ.sup (fun p : Fin m × Slot m => (code p.1 p.2).bound)

theorem bound (k : Fin m) (s : Slot m) : (code k s).bound < degree m + 1 :=
  below (fun p : Fin m × Slot m => (code p.1 p.2).bound) (k,s)

def coefficients (k : Fin m) (s : Slot m) : Code (Input m) (Point (degree m + 1)) :=
  (code k s).vector _

theorem value (k : Fin m) (s : Slot m) (z : Fin m → K) (M : Surface m K) (t : K) :
    Fast.value (val (coefficients k s) (z,M)) t =
      Slot.test M.lhs M.mid M.rhs (Function.update z k t) s :=
  (PowerF.vector_ok _ (bound k s) _ _).trans (at_code _ _ _ _ _)

end Axis
end Rank2.Expose

