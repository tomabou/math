import NR15.Flag.OrderedShows
import NR15.Flag.PaleLoad

/-! The response computed on the entire cell really is the result
of deleting the old hub coordinate. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

open TF
namespace Pale
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)



variable [Fintype L]

variable [DecidableEq F] (valid : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))


variable {path : Fin n → Entry d} {π : ↥(TF.Children z k) → ℕ}
  (order : Function.Injective π)
  (scan : Trace F (Wins π (stamp d)) (top d) path (top d ∘ path) token)

local notation "h₀" => Hubs.hub R k
def removeStem (F : Type) [Field F] (i : Fin N) := mask F {j | j ≠ i}

theorem keeps {x : Fin N → F} (e : x i = 0) : removeStem F i x = x :=
  on_zone.mp (zone_iff.mpr fun _ g => fun p => g (p ▸ e))

theorem stops (i : Fin N) : removeStem F i (axis F i) = 0 := by
  apply mask_off
  intro j h t
  exact h (by simp [axis,show j ≠ i from t])

include a e c safe m seen

theorem projected (b : Entry d) : top d b = removeStem F h₀ (raw d b) := by
  have child := boxes seen
  let pivot : ↥(Children z k) := ⟨z.hubs.ofAxis (R.hub k),
    (z.belongs _).trans (R.own k)⟩
  have st := step a.saved a.odd c.labels.1.forgetful ((Calendar.panel a e z c).sound safe) m
  have tab := tabulate child pivot st z.L₀ (shear_injective z)
    (A:=contact z) (d:=trial z k) (read_eq z k)
  have w : raw d b ∈ zone F (grove R k) := by
    have show0 := fun i => Shadow.shows_exact (z.loaded.shape a.odd) c.labels.1.forgetful (seen i)
    apply zone_iff.mpr
    intro i p
    by_contra n
    have no (j : Cells d) : coords d j i = 0 :=
      by_contradiction fun t => n (zone_iff.mp (Shadow.at_parent show0 j) i t)
    apply p
    let f := coord F i
    exact Heavy.project_zero (contact z) (trial z k) _ f
      (Heavy.kills (o:=owner (unit d)) (stem:=z.hubs.hub)
        (v:=vector (unit d) (faces d)) (fun j => no ⟨j.1,none⟩)
        (by
          rintro ⟨j,⟨_|u,h⟩⟩
          · exact (h rfl).elim
          exact no ⟨j,some u⟩) (select (unit d) b))
  ext i
  by_cases t : i = R.hub k
  · subst i
    rw [removeStem,bit,ite_eq_right (by simp)]
    exact tab.free b
  rw [removeStem,bit,ite_eq_left (show i ∈ {j | j ≠ h₀} from t)]
  exact Shadow.outside _ w t
end Pale
end NR15.Flag.Ordered
