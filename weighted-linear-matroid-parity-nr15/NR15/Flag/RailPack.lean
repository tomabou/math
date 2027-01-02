import NR15.Flag.RailSettle

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rail
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}


open NR53.Phys.Uncut
variable {ι : Type*} {δ : ℝ}

variable {g₀ : ℕ}

abbrev Case (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) × (Glass.Desk F × Mem ℕ) × Grid F × Mem Bool

def pack (n d H M : ℕ) (z : Shelf F) (V U : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (u : Addr) (h : Mem F) (a : Mem ℕ) : Case F :=
  (((n,d),H,M),(ingress z V d D p₀ u h,a),U,z.cut)

def charge (δ : ℝ) (N H M : ℕ) :=
  2*Refit.setup N H + Refit.expense δ N H M

structure Admit (n d N H M g₀ : ℕ) (z : Shelf F) (V : Grid F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (u : Addr) (h : Mem F) (a : Mem ℕ) (y : Cabinet F) : Prop where
  allowed : Refit.Allowed n d N H M g₀ (cargo z D p₀) y (desk z V d D p₀ u h a).start
  good : (ingress z V d D p₀ u h).pack.Good
  width : z.width = n
  delay : (ingress z V d D p₀ u h).delay ≤ logFactor N
  cost : (ingress z V d D p₀ u h).total ≤ 2*Refit.setup N H

theorem Grant.admit
    (g : Grant task s d N H M b t T z V U D p₀ u h a c f ρ π τ Q A₀ A)
    (w : Refit.Allowed n d N H M g₀ (cargo z D p₀) y (desk z V d D p₀ u h a).start) :
    Admit n d N H M g₀ z V D p₀ u h a y := by
  have c := g.count
  have a := g.scale.wide
  have j := g.scale.room
  have l := g.scale.rank
  have m := g.runs
  have v := g.ok.width
  refine ⟨w,g.base.good,v,logFactor_mono (show D.1 ≤ N by omega),?_⟩
  change ((d:ℝ)+D.1+2)*Merge.price (z.width+z.old.1) ≤ _
  rw [Refit.setup,← mul_assoc]
  apply mul_le_mul _ (Glass.price_mono (by omega)) (zero_le_one.trans (Merge.floor _)) (by positivity)
  exact_mod_cast (show d+D.1+2 ≤ 2*(H*H+1) by omega)

namespace Admit
variable (e : 0 < δ) (w : Admit n d N H M g₀ z V D p₀ u h a y)
include w e

theorem funds : Refit.expense δ N H M ≤ charge δ N H M :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (zero_le_one.trans (Refit.setup_one ..)))

theorem one : 1 ≤ charge δ N H M := (Refit.cost e w.allowed).2.2.1.trans (w.funds e)

theorem open_fee : (ingress z V d D p₀ u h).total ≤ charge δ N H M :=
  w.cost.trans (le_add_of_nonneg_right (zero_le_one.trans (Refit.cost e w.allowed).2.2.1))

end Admit
end NR15.Flag.Rail
