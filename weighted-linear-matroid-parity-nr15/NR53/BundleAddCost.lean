import NR53.BundleFlagsKeep

/-! Both directions are charged one gather, with a constant number of scalar accesses per candidate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {Z : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}

theorem paid_occupied {Y₀ : I → Shelf} (p : Paid F x Q T) (s : Paid F x Y₀ T)
    (d : Paid F x D T) (h : Budget T) (u : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => gather (occupies (Q i)) (Y₀ i) (D i)) T := by
  apply (p.pair (s.pair d)).seq
  refine paid_gather (f:=fun i => occupies (Q i)) (V:=fun _ => 1)
    Paid.input.snd.fst Paid.input.snd.snd h (fun _ => le_rfl) (by simpa using u) ?_
  exact ((Fixed.num 0).lt (Fixed.var.fst.fst.get Fixed.right).fst.fst).paid _ (fun _ => le_rfl)

theorem paid_enroll {Z : I → Sides} (p : Paid F x B₀ T) (s : Paid F x Z T)
    (d : Paid F x D T) (h : Budget T) (u : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => enroll (B₀ i) (Z i) (D i)) T :=
  (paid_occupied p.fst s.fst d h u).pair (paid_occupied p.snd s.snd d h u)

end NR53.Reserve.Bundle
