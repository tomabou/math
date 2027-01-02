import NR15.Cut.Interval
import NR15.Cut.Rules
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cut

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}

variable {L : Ids}
local notation "φ" => Cut.gather n κ L

local notation "Λ" => orderTag n (Cut.gather n κ L)
local notation "Γ" => orderTag n κ


namespace Choice
variable (e : Choice κ.1 (large p κ μ cap) L) (h : Hull.Given n d N H Q κ D p₀ μ m)
    (g₀ : Uniform κ cap)
include e h g₀

theorem edge (z : Edge (Λ) k l) : Edge (Γ) (L.2 k) (L.2 l) := by
  obtain ⟨j,u,a,b,w,t₀⟩ := z
  change l < L.1 at b
  have r : k < l := a
  have x : j ∈ Old.area n κ (L.2 k) := by rw [← area (L:=L) (r.trans b)]; exact u
  have y : j ∈ Old.area n κ (L.2 l) := by rw [← area (L:=L) b]; exact w
  refine ⟨j,x,e.order r b,e.bound b,y,?_⟩
  intro t s v c
  have d := interval h g₀ (show L.2 k < t from s) v (e.bound b)
    (e.selected (r.trans b)) (e.selected b) x y c
  obtain ⟨q,f,rfl⟩ := e.all (v.trans (e.bound b)) d
  have z₁ : k < q := lt_of_not_ge fun d => by
    rcases d.eq_or_lt with rfl|d
    · exact (Nat.lt_irrefl _) s
    · exact (e.order d (r.trans b)).not_ge (Nat.le_of_lt s)
  have z₂ : q < l := lt_of_not_ge fun d => by
    rcases d.eq_or_lt with rfl|d
    · exact (Nat.lt_irrefl _) v
    · exact (e.order d f).not_ge v.le
  apply t₀ q z₁ z₂
  change j ∈ Old.area n (φ) q
  rw [area f];exact c

end Choice

end NR15.Cut
