import NR15.Flag.WharfDistinct
import NR15.Flag.ZoneSafe
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}

variable {I L : Type} [DecidableEq I] [DecidableEq L] 
    {n k t i j : ℕ} {d : I → Ledger F n L} {v : I → ℕ} {b : I}
    {u : Form F} {l m : I}

open Crossing Bundle
variable [Fintype I] {s p : I → ℤ} {x : Deck.Input}
    (w : Spec u d v b k)
    (h : Deck.Source d s p v (addr u d v) x)

include w
theorem Spec.side (m : I) (e : m ≠ b) (j : Fin (d m).n) :
    Zone.Quiet (N u.2) (addr u d v ⟨m,some j⟩) ∧ addr u d v ⟨m,some j⟩ ∉ Zone.arms (N u.2) k := by
  refine ⟨w.quiet_arm j,?_⟩
  change arm u (v m) j.val ∉ _
  rw [w.for_others e]
  exact w.other m e j

theorem Spec.reserve {i : ℕ} (a : beginAt u.2 ≤ i) (b : i < beginAt u.2 + 2*N u.2) :
    i ∈ Zone.arms (N u.2) k := by
  obtain ⟨t,e⟩ := w.birth
  unfold beginAt at a b
  rw [e] at a b
  exact Zone.reserve a b

include h
theorem Spec.support : Crossing.support (Deck.row x (v b)).2 false ⊆ Zone.arms (N u.2) k := by
  intro i p
  obtain ⟨j,a,_,rfl⟩ := mem_pool.mp p
  let y : Fin (d b).n := ⟨j,a.trans_eq (h.stores b).len⟩
  rw [h.names b y]
  exact w.inside y
end NR15.Flag.Aux.Wharf
