import NR15.Tier.CfStorm
import NR15.Flag.RRMove

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}


namespace Arc

namespace Scope
variable (u : Scope κ fees π K χ gate)
include u

set_option maxHeartbeats 2800000 in
theorem upper (w : Upper.Kept (Restricted gate rel Δ (orderTag n κ).Known) r o γ root τ p s P A₀)
    (v : Start κ (job κ fees) π o γ.zone τ)
    (fit : FitsInside γ.full A₀ (physical K))
    (odd : ∀ i, s i % 2 = 1) (uni : γ.uniform s)
    (safe : Disjoint (Old.area n κ k) γ.hidden)
    (x : o ≤ k) (y : k < o+γ.nodes) (g : gate (Old.area n κ k)) :
    Heard (Retie.next n κ fees) π (physical K) rel Δ k := by
  induction w with
  | real a => exact u.real a v fit odd uni x y g
  | cut => rw [Upper.nodes] at y;omega
  | @merge o c d _ _ _ _ _ _ _ _ a b e h j =>
    obtain ⟨l,m⟩ := FitsInside.join (α:=c.full) (β:=d.full) fit a.clean.build.confined b.clean.build.confined e
    rw [Upper.uniform] at uni
    rw [Upper.nodes,← Nat.add_assoc] at y
    rcases lt_or_ge k (o+c.nodes) with t|t
    · exact h (v.sub Set.subset_union_left) l odd uni.1 (safe.mono_right Set.subset_union_left) x t
    have old := refine_upper (chk₁:=(orderTag n κ).Known) a (fun _ _ _ _ _ _ _ _ _ h => h.1)
    have z := v.across e old odd u.feed l
    exact j z m odd uni.2 (safe.mono_right Set.subset_union_right) t y
  | @raise o c _ _ _ _ _ _ l _ _ _ _ a pos held allow legal off cross small ran all entry ih =>
    rw [Upper.nodes,← Nat.add_assoc] at y
    rcases lt_or_ge k (o+c.nodes) with t|t
    · exact ih v (Upper.Build.down fit a.clean.build cross) odd uni safe x t
    have eq : k = o+c.nodes := by omega
    subst k
    have z : c.zone = Old.area n κ (o+c.nodes) := Set.ext (fun i => (entry.1.area i).symm)
    have dis : Disjoint c.zone c.hidden := z.symm ▸ safe
    obtain ⟨q,s₁,m⟩ := actual a dis uni
    rw [← m] at entry
    have r₀ := Kept.raise q pos held allow legal off cross small ran all entry
    exact u.real r₀ v fit odd s₁ x
      (by rw [Spin.Structure.nodes,← Nat.add_assoc,m];omega) g
  | adjust _ oo e ih =>
    exact ih (v.reset fun i h => (e i h).1) fit oo
      (Upper.uniform.congr uni (fun i h => (e i h).2.2.1.symm)) safe x y

end Scope
end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

