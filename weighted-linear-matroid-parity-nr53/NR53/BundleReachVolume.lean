import NR53.BundleReachCover

/-! Sum of all probes in the final pass when temporary reservations are disabled. -/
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
variable {C : I → Reserve.Config F} {ZZ : I → Pause F} {A₂ : I → Sides} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}
variable {Z : I → Mem Bool} {A₁ : I → Inbox} {c₀ : X → Reserve.Config F}
variable {v₀ : X → Badge} {r₀ : X → Mem ℕ} {e₀ : X → Reserve.Event} {b₂ : X → Mem Bool}
  {h₀ : X → Inbox} {y₂ : X → ℕ} {b₃ : X → Data F} {m₂ : X → Splice.Settings F}
open Finset
variable {q₂ : Index} {u₂ : ℕ → ℕ × ℕ}
variable {dₐ : Alarm.Record} {Dₐ : I → Alarm.Record} {Wₐ : I → Shelf}

theorem volume_split (q : Index) (h : Splice.Settings F) (y : Mem Bool) (d : Ids) :
    volume q h y d = NR53.Tape.expense d (fun i => degree q (i+1)) +
      d.1 * (h.1.2.2.2.2+1) + 2 * NR53.Tape.expense d (localCost h.1.2 y) := by
  simp [volume,NR53.Tape.expense,quantity,sum_add_distrib,mul_sum,Nat.mul_add,Nat.add_assoc]

theorem terminal_volume (s : Simple d) (v : More base q t) (h : Splice.Settings F) :
    volume q h (fun _ => false) d ≤ t + d.1*(h.1.2.2.2.2+1) := by
  rw [volume_split]
  have e := s.charge v (f:=fun i => i+1) (fun _ _ e => Nat.succ.inj e)
  have l : NR53.Tape.expense d (localCost h.1.2 (fun _ => false)) = 0 := by
    simp [NR53.Tape.expense,localCost]
  rw [l,mul_zero,add_zero]
  exact Nat.add_le_add_right e _

end NR53.Reserve.Bundle
