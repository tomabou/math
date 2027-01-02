import NR53.SheetOpen

/-! Combining stack extraction with both numerical passes. The fee is bounded using the raw and reduced node counts separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Packing
variable {d₀ : IndexStack F} {I : Type*} {σ δ : ℝ}

abbrev Sheet (F : Type) := Depot F × Revision F
def sheet (r p : ℕ) (z : Depot F) (v : Addr) (l u : Answer) (x : Tableau F) : Sheet F :=
  (z,revision z.1.1.1.1.1 r p v l u x)

/-! All entry conditions for the archive passes are obtained from the tracked search state and the tight answer. -/
theorem Holds.twins (g : Holds A w L J S a d v l x) (h : Twin a (shades n x))
    (c : Masks u K T) (e : Tight A w L J S K T) :
    Twin (a.restrict e.sub) (shades n (replace (revision n r p v l u x))) := by
  obtain ⟨C,b,m,z,_⟩ := g.form
  obtain ⟨B,k,y,_⟩ := m.pivot g.cost e
  let Y := revision n r p v l u x
  have f : Flip.Encodes (replace Y).1 B (Spin.switched b (a.used (J ∆ K) T).reverse) :=
    Flip.correct (g.names.valid g.mask c m z e) k y.alt
  unfold shades at h ⊢
  rw [funext z.color] at h
  rw [funext f.color,side_change]
  exact h.turn _ _

end NR53.Branched
