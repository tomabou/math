import NR15.Flag.TagEdge
import NR15.Root.Entrance

/-! The amount reserved at one physical merge is linear in the
number of black axes outside its heavy arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

variable {d b}

open NR15.Root.Flag Wires
variable {A₀ : TagTree.Array} {μ : Mem ℕ}
    {w : Sequence (Cells d) F} {e : Cells d → ℕ} {n : ℕ}
    {y : Wires.Flagged F} {K₀ : ↥(TF.Children z k) → ℕ} {tag : L → ℕ}
    {src : Fin w.length → ∀ i, (d i).Slot}
    (size : Wires.len y.1 = w.length)
    (u : ∀ j, pins (post d) (address d) (select (unit d) (src j)) = (w.get j).2)
    (seen : Reach e (post d) w y) (p₀ : Function.Injective e)
    (ready : ∀ i : Cells d, post d i ≠ i →
      TagTree.Valid A₀ n (μ (e i)) ((tagsOf i).image tag) (2 + K₀ i.1))

local notation "Z₀" => proofs y n μ A₀

open NR15.Root.Loom

variable {G : Finset (Cells d)} (g : Accepted (input d) (post d) (start d) (order d)
    G (charcoal d) w)

def tagCost (d : ↥(TF.Children z k) → Ledger F N L) (G : Finset (Cells d))
    (K₀ : ↥(TF.Children z k) → ℕ) := 10 + 4 * darkQuota (charcoal d) G + ∑ i, K₀ i

include size u seen p₀ ready g in
theorem tag_at (j : Fin w.length) :
    TagTree.Valid (TagTree.add (Z₀)) (n + w.length) (n+j.val)
      ((sum (named d) (src j)).image tag) (tagCost d G K₀) := by
  apply (proof_at size u seen p₀ ready j).mono
  have h := g.width (w.get j) (List.get_mem _ _)
  unfold tagCost
  omega

include size seen g in
theorem tag_width (j : ℕ) (m : j < Wires.len y.1) :
    (Wires.arms y j).1 ≤ 2 * darkQuota (charcoal d) G + 4 := by
  have t := m.trans_eq size
  rw [(seen.support j t).2]
  exact card_image_le.trans ((card_filter_le _ _).trans
    (g.width (w[j]) (List.getElem_mem t)))

end TF
end NR15.Flag.Ordered
