import FastLDMI.DTree.Warp
import FastLDMI.Tier.Sectional.Submatrix

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

/-! # Exact local transition on the two copies of the scoped axes -/

namespace Warp
variable (w : Warp s ρ o h) (u : Route.Step policy x s y)
include w u

omit [Fintype W] [DecidableEq W] in
theorem region (e : V ≃ Fin m) {v : Batch.Frame V K} (p : s.frame = some v) :
    Tier.Emit.Region (Trial.region e s) (e ∘ ρ) (Trial.packet e s v)
      ((v.collect s.item.hub).pack ρ o h) := by
  have b (i : Fin m) : Tier.Emit.domain s.deck e s.item.hub i ↔ Trial.region e s i :=
    (Tier.Emit.domain_eq ..).trans (u.good.group _)
  have c (i : W) : Trial.region e s (e (ρ i)) := (w.arg e).mem i
  refine ⟨w.arg e,?_,?_,?_,?_,?_,?_⟩
  · exact congrArg e (w.first.trans (u.frame p).2.symm)
  · exact congrArg e w.last
  · ext i j; simp only [Trial.packet,Tier.Emit.enlarged,Disk.pack,submatrix_apply,
      of_apply,b,Function.comp_apply,c,and_self,if_true,Equiv.symm_apply_apply]
  · ext i j; simp only [Trial.packet,Tier.Emit.enlarged,Disk.pack,submatrix_apply,
      of_apply,b,Function.comp_apply,c,and_self,if_true,Equiv.symm_apply_apply]
  · exact fun _ _ n => if_neg (fun p => n ⟨(b _).mp p.1,(b _).mp p.2⟩)
  exact fun _ _ n => if_neg (fun p => n ⟨(b _).mp p.1,(b _).mp p.2⟩)

theorem primary (e : V ≃ Fin m) :
    Tier.block (e ∘ ρ) (Stream.primary e s) = (arrow s ρ o h).change := by
  unfold Stream.primary arrow
  cases p : s.frame with
  | some v => exact (w.region u e p).change (Route.packet_valid e u.good _ p).basis.unit
  | none =>
    rw [show Tier.block (e ∘ ρ) (1 : Polar.Change (Fin m) K) = 1 from
      Sectional.restrict_one (Sectional.span_lift (w.arg e))]
    change 1 = turn K {h} * (slide 0 * Polar.basis 1) * turn K {o}
    rw [w.center u p,slide_zero,basis_one,Matrix.one_mul,Matrix.mul_one,turn_twice]

omit u [Fintype V] [Fintype W] [DecidableEq V] in
theorem linear (e : V ≃ Fin m) :
    (Stream.linear e s).submatrix (e ∘ ρ) (e ∘ ρ) = fan o (s.item.row ∘ ρ) := by
  ext i j
  by_cases p : i = o
  · subst i; simp [Stream.linear,Stream.base,fan,w.first]
  have v : (e ∘ ρ) i ≠ e s.origin := by simp [← w.first,w.span.inj.eq_iff,p]
  rw [Stream.linear,submatrix_apply,fan,updateRow_ne v,fan,updateRow_ne p]
  simp [one_apply,w.span.inj.eq_iff]

omit u [Fintype V] [Fintype W] [DecidableEq W] in
theorem contact (e : V ≃ Fin m) :
    (Stream.contact e s).submatrix (e ∘ ρ) (e ∘ ρ) = s.item.low.B.submatrix ρ ρ := by
  ext i j
  have m (i : W) : ρ i ∈ s.item.scope := w.span.mem i
  simp [Stream.contact,m]

theorem motion (e : V ≃ Fin m) :
    Tier.block (e ∘ ρ) (Stream.motion e s) =
      (arrow s ρ o h).change * fuse o (s.item.row ∘ ρ) (s.item.low.B.submatrix ρ ρ) := by
  have b := w.arg e
  have c := Trial.localize e u.good
  have d := linear_unit e u.good
  have q : Borderless (Trial.region e s) (Stream.linear e s) :=
    fun _ _ n => Sectional.confined_split c.linear n
  rw [Stream.motion,Sectional.block_mul b
    (Sectional.confined_split (Route.confined_primary u.good c)),w.primary u]
  change _ * Tier.block (e ∘ ρ) (basis (Stream.linear e s) * slide (Stream.contact e s)) = _
  rw [Sectional.block_mul b (Sectional.confined_split (Sectional.confined_basis c.linear d)),
    Tier.block_basis q b d,Tier.block_slide b,w.linear,w.contact]
  rfl

end Warp

end
end FastLDMI.DTree
