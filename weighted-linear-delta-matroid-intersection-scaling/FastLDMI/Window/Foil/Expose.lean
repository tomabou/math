import FastLDMI.Window.Foil.Gate
import FastLDMI.Tier.Rewrite.Dual

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Foil
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m d : V → V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K}
namespace Gate
variable (u : Gate P Y C h l f x o)
include u

theorem peel : Peel P Y (· ∈ C) h l (strip C f) x (expose x o C h f) := by
  obtain ⟨_,_,w,-⟩ := u.low
  refine ⟨⟨u.left,u.label,fun i p => (if_neg p).symm,fun i p => (if_neg p).symm,
    fun i p => (if_neg p).symm,?_,u.closed,u.fixed,?_⟩,u.skin,u.ordinary,supported,
    ⟨f,o,u.fork,u.lens,fun _ p => strip_get p _⟩⟩
  · intro i p; rw [u.lens.price _ p,w.prices i p]
  change x.B = remainder x.m (Table.inBasis _ (openB x o C h f))
  have z : Aligned x.m (inside C o.B) := inside_aligned (fun _ d => (u.label _).mp d) _
  rw [mask_change u.group,openB,mask_add z,between_mask u.free]
  exact (Tier.Rewrite.inBasis_inv (fan_unit ((strip_get u.left f).trans w.ready.1)) x.B).symm

theorem lower : Skin P Y (expose x o C h f) := by
  obtain ⟨_,N,-,q⟩ := u.low
  have r := u.lens.cache q
  refine ⟨u.fixed,?_,?_⟩
  · intro i j e
    by_cases p : i ∈ C
    · exact of_not_not fun n => r.border i j p ((u.closed e).mp p) n e
    change openB x o C h f i j = 0
    rw [openB,add_apply,u.free i j (u.peel.aligned e),inside_zero p,zero_add]
  intro i
  by_cases p : i ∈ C
  · exact ⟨N,by rw [← closed_clan u.closed p];exact r.stored i p⟩
  obtain ⟨L,b⟩ := u.skin.stored i
  rw [u.peel.classes p,u.peel.root_out p,u.peel.names _ p] at b
  exact ⟨L,b.congr rfl ⟨fun _ m => (u.peel.price _ (mt (u.closed m).mp p)).symm,
    fun _ _ _ _ => rfl⟩⟩

end Gate

end Foil

end
end FastLDMI.Gliding
