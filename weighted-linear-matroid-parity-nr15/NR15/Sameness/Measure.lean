import NR15.Sameness.Project
import NR15.Sameness.Inverse
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}

variable {Y : Set (Fin n)}

theorem Comparable.measure (z : Comparable A₀ A₁ H₀ H₁ D G root)
    (h : Radius.Window p p' D t₀) (b : A₀ 1 = 1) (v : A₁ 1 = 1)
    (y : Complete root Y)
    (m : Bound p' p' (shift (g'.chain (paired H₁)) (proj Y)) t₁) :
    Bound p p (shift (g.chain (paired H₀)) (proj Y)) (t₁ + 2*t₀) := by
  let q := (changed (ren z.unit)).chain (g.chain (paired H₀))
  let q' := g'.chain (paired H₁)
  have j : form ((change (ren z.unit)).trans (A₀.trans (pairing H₀))) = forestForm H₁ A₁ :=
    Contacts.physical_unique ((table z.unit _).trans z.chart.symm)
  have r := h.relative (g:=q) (g':=q') (change_one z.unit (root_one b H₀))
    (root_one v H₁) j (fun x => by
      rw [renamed,root_mat g b,root_mat g' v]
      exact z.link x)
  have e : shift (q.reverse.chain q') (shift q (proj Y)) = shift q' (proj Y) := by
    rw [shift_chain q.reverse q',unshift]
  change Bound p' p' (shift q' (proj Y)) t₁ at m
  rw [← e] at m
  have u := m.unconj r
  change Bound p p (shift ((changed (ren z.unit)).chain (g.chain (paired H₀))) (proj Y)) _ at u
  rw [shift_chain (changed (ren z.unit)) (g.chain (paired H₀)),projection z.unit z.pair y] at u
  exact u


end NR15.Sameness
