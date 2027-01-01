import FastLDMI.Window.Patch.Aperture

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Patch
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D : Decision V K} {order : List V} {b₀ : Bed V K}

/-- All indices exposed by this layer have the prescribed contact,
arm order and recursively exposed children in the transformed table. -/
def Coverage (Y : Tier.Bin V K) (z : Store V K) (order : List V) (d : ℕ)
    (X : Matrix V V K) :=
  ∀ ⦃i y f⦄, Arbor.below z i = some (y,f) →
    Aperture Y order d (cut z.m i) (z.m i) f y X

variable (w₀ : Tier.Pending P Y z M θ)
include w₀

theorem Coverage.child (r : Coverage Y z order d X)
    (e : Arbor.below z i = some (y,f)) :
    Deep Y order d (cut (release z).m i) ((release z).m i)
      ((release z).nodes ((release z).m i)) X := by
  have p : cut (release z).m i = Crown.part (cut z.m i) y.m i := by
    ext j
    rw [mem_cut,Crown.mem]
    change (fun j => scatter z j = scatter z i) j ↔ _
    rw [w₀.released_region e]
    simp [Arbor.region]
  have q : (release z).nodes ((release z).m i) = y.nodes (y.m i) := by
    change recover z (scatter z i) = _
    rw [recover,below_eq (w₀.same i),e]
    exact congrArg _ (Tier.Pending.scatter_on e rfl)
  rw [p,q]
  change Deep _ _ _ _ (scatter z i) _ _
  rw [Tier.Pending.scatter_on e rfl]
  exact (r e).below i (mem_cut.mpr rfl)

theorem former (e : z.B = remainder z.m A) :
    (undo z).transformed z.B = remainder z.m ((undo z).transformed A) := by
  rw [← apply_def w₀.undo_ok,← apply_def w₀.undo_ok,e]
  exact (mask_change (aligned w₀.undo_ok) A).symm

theorem Coverage.mask (r : Coverage Y z order d ((undo z).transformed A))
    (e : z.B = remainder z.m A) :
    (release z).B = remainder (release z).m ((undo z).transformed A) := by
  ext i j
  change reload z i j = remainder (scatter z) _ _ _
  rw [reload,of_apply]
  split
  · rename_i t
    cases f₀ : Arbor.below z i with
    | none =>
      have a : scatter z i = scatter z j := by simp [scatter,below_eq t.symm,t,f₀]
      rw [remainder_between _ _ _ _ a]
    | some v =>
      obtain ⟨y,f⟩ := v
      have a := (r f₀).cells i j (mem_cut.mpr rfl) (mem_cut.mpr t.symm)
      simp only [Tier.Pending.scatter_on f₀ rfl,Tier.Pending.scatter_on f₀ t.symm,
        decoded,remainder,Matrix.sub_apply,Tier.Sectional.diagonal,Matrix.of_apply] at a ⊢
      split <;> simp_all
  rename_i t
  rw [former w₀ e,remainder_get t,remainder_get (w₀.apart t)]

end Patch

end
end FastLDMI.Gliding
