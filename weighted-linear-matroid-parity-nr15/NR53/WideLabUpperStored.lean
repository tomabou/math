import NR53.WideLabUpperRemap
import NR53.ShrinkEdge

/-! The ordered rectangle supplies every physical contact on a visible branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Matrix Finset Skew Wedge
variable {F : Type} [Field F] [DecidableEq F] {n m r p h d o : ℕ}
variable {x : Shrink F} {e : Fin m ↪ Fin n} {a : Addresses}
  {s : Fin n → Bool} {i j k : Fin m} {C : Matrix (Fin n) (Fin n) F}
  {π q : Fin n → ℤ} {m₀ : Bool} {α : Spin.Structure (Fin n)}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
variable {B : Form F (Fin m → F)} {b : Fin m → ℤ} {t₀ : Replace.Packet F} {y : Tableau F}
  {V : Set (Fin m)} {R : Mem (Grid F)} {D : Grid F}
open Front

namespace Ordered
variable {Y : Tableau F} {T : Replace.Packet F}
open Wedge.Spin.Deferred
variable {ρ : Fin n → Fin n} {α₀ : Upper (Fin n)}

theorem upperRead (h : Flip.Encodes Y.1 C (rowBits n d))
    (t : Upper.Kept (orderTag n T).Known m₀ 0 α₀ ρ π q (tones n d) P₀ A₀)
    (c : T.1 = α₀.nodes) (b : Spin.Blank α₀.full H₀)
    (v : Spin.physical (Spin.forestForm H₀ A₀) = C) :
    let R := (ordered n d Y T).result
    Upper.Routed (orderTag n T) (StoredAt n d R) m₀ 0 α₀ ρ π q (tones n d) P₀ A₀ ∧
      StoredAt n d R T.1 Set.univ H₀ := by
  let x := ordered n d Y T
  let a := Equiv.refl (Fin n)
  have p : leafBits n Y = rowBits n d := funext h.color
  have s : x.color a = tones n d := congrArg signs p
  have u : x.Starts a Set.univ (Spin.forestForm H₀ A₀) := by
    intro i _ e j _ _
    change Y.1.2.1 i.val = true at e
    rw [h.color] at e
    exact (h.row i j e).trans (congrFun (congrFun v.symm i) j)
  rw [← s] at t
  obtain ⟨r,w⟩ := Contacts.Remap.Work.upperSaved (placed h T) (Set.subset_univ _) t c u b
  change Upper.Routed _ _ _ _ _ _ _ _ (x.color a) _ _ at r
  rw [s] at r
  exact ⟨r.map (fun _ _ _ _ _ => stored p),stored p w⟩

end Ordered
end NR53.Branched
