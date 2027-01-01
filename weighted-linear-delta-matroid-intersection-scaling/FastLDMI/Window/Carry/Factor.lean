import FastLDMI.Window.Carry.Advance

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

theorem away {S : Finset V} (a : contains S g)
    (r : ∀ i ∈ S, δ.rate i = 0) (p : ∀ i ∈ S, m i ∈ S)
    (s : ∀ i, δ.group i ∈ S → i ∈ S) :
    δ.forward * (pending m g).forward = (pending m g).forward * δ.forward := by
  have e (i) (n : (pending m g).rate i ≠ 0) : δ.rate ((pending m g).group i) = 0 :=
    r _ (p _ (a (by intro y; exact n (by simp [Decision.rate,pending,y]))))
  have d (i) (n : δ.rate i ≠ 0) : (pending m g).rate (δ.group i) = 0 := by
    have h : g (δ.group i) = 0 := zeroed a (fun q => n (r i (s i q)))
    simp [Decision.rate,pending,h]
  rw [fusion e,fusion d,add_comm δ.mix]

variable (z₀ : Tier.Move P Y x L D u θ) (v₀ : contains (full D) f)
include z₀ v₀

theorem exchange :
    let m := (move P.mate x D u).m
    let k := undo (compose P.mate x D u)
    let v := pending m (after x.m D f)
    k.forward * v.forward = v.forward * k.forward := by
  apply away (kept z₀ v₀)
  · intro i y
    simp [Decision.rate,undo,closed_full z₀ (Gain.mem_full.mp y)]
  · intro i y
    exact (Gain.released_full z₀ ((advance_ok z₀).1.fixed i trivial)).mpr y
  intro i y
  exact (Gain.next_full z₀ (z₀.fixed i)).mp y

theorem factor :
    combined P.mate x D u * (pending x.m f).forward =
      (pending (move P.mate x D u).m (after x.m D f)).forward *
        ((undo (compose P.mate x D u)).forward *
         (pending x.m (part (Motor.consumed x.m D) x.m f)).forward) := by
  rw [combined,← equal_undo z₀,← parts (Motor.consumed x.m D) x.m f z₀.old_fixed,
    ← Matrix.mul_assoc,Matrix.mul_assoc (undo (compose P.mate x D u)).forward D.forward]
  rw [show part (Motor.consumed x.m D)ᶜ x.m f = waiting x.m D f from rfl,
    carry z₀ v₀,exchange z₀ v₀,Matrix.mul_assoc]

end Carry

end
end FastLDMI.Gliding
