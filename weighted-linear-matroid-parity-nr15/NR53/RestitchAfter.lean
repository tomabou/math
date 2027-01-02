import NR53.RestitchReady
import NR53.RestitchPlayed
import NR53.RestitchProject
import NR53.RestartTransition

/-! A tight answer returns a complete new search surface and a matching indexed directory. The priority rule is proved from the actual exchange transcript. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}

def attach (p : ℕ) (y : Package F) :=
  (convert y,Restitch.rebuild y.1 p y.2.1.1)

theorem Rebuilt.legal {y : Package F} (b : Rebuilt A w L J S l y) :
    p ≤ y.1.width ∧ y.1.rows ≤ y.1.width := by
  obtain ⟨_,_,_,_,_,_,_,k⟩ := b
  rw [k.size]
  exact ⟨k.sizes.2,k.small⟩

theorem Rebuilt.attach_full {y : Package F} (b : Rebuilt A w L J S l y)
    (g : Restitch.Priority y.1 y.1.width) :
    Branched.Full A w L J S l (attach p y).1 (attach p y).2 := by
  obtain ⟨_,_,_,_,_,_,_,k⟩ := b
  rw [k.size] at g
  exact k.resume g

end NR53.Branched.Restart
