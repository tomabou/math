import NR53.RibbonGroups
import NR53.RibbonSource

/-! The current real tableau fixes all row colors. The filtered packet of every anchored full state has the interval property, independent of the next exchange. -/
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
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}

theorem original_color (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) :
    let n := z.1.1.1.1.1
    let d := z.1.1.1.1.2
    Organized (Bands.colors n x.1.2.1) (initialArchive z) ∧
      (Bands.rowSet n x.1.2.1).card = d := by
  obtain ⟨w₀,t,r⟩ := a₀.organized b₀
  let n := z.1.1.1.1.1
  let d := z.1.1.1.1.2
  have e : Bands.colors n x.1.2.1 = side (small n d) := by
    funext i
    have q := congrFun t i
    change signs (Bands.colors n x.1.2.1) i = signs (side (small n d)) i at q
    cases h : Bands.colors n x.1.2.1 i <;> cases k : side (small n d) i <;>
      simp [signs,h,k] at q ⊢
  have c : Bands.rowSet n x.1.2.1 = small n d := by
    ext i
    change i ∈ univ.filter (fun i => Bands.colors n x.1.2.1 i = true) ↔ _
    rw [e]
    simp [side]
  exact ⟨e.symm ▸ w₀,by rw [c,small_card r]⟩

end NR53.Branched.Restart
