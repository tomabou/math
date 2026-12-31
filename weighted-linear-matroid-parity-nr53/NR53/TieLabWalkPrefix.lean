import NR53.TieLabWalkRun

/-! Compose the actual bounded program with its own numerical trace. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}
variable (v : Node x c u N) (e : Guard.Kit F δ) (z : Solver F δ)

theorem Node.prefix_record (n : ℕ) : ∃ b, Track e z v n b := by
  induction n with
  | zero => exact ⟨_,start_record v e z⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨f,t,l,g⟩ := (v.run e z n).step e z
    have eq : v.endAt e z (n+1) = ((v.run e z n).next e z).B := rfl
    refine ⟨b.append f,?_,?_,?_⟩
    · rw [eq]
      exact concat h.path t
    · rw [eq,Node.elapsed,sum_range_succ]
      have q := h.elapsed
      simp only [Node.elapsed,Node.endAt,timeRoom,NR53.Counts.append] at q l ⊢
      omega
    rw [eq,Node.paid,sum_range_succ,Nat.cast_succ,charge_add]
    have q := h.payment
    unfold Node.paid Node.endAt at q
    linarith only [q,g]

end NR53.Branched.Rescan.Outer
