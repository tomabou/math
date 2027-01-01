import FastLDMI.Window.Carry.Token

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

open Queue
variable {flag : Bool} {il : List V} {a₀ p₀ : Slot V K} {slots : List (Slot V K)}

theorem compress (flag : Bool) (m : V → V) (f : V → K) (w : ∀ i, m (m i) = m i)
    (a : il.Nodup) :
    Queue.forward (il.map (token flag m f)) =
      (pending m (part il.toFinset m f)).forward := by
  induction il with
  | nil =>
    ext i j
    simp [Queue.forward,pending,part,Decision.forward,Decision.rate,Decision.mix]
  | cons h il ih =>
    obtain ⟨t,r⟩ := List.nodup_cons.mp a
    rw [List.map_cons,Queue.forward_cons,one_token,ih r,List.toFinset_cons]
    have p := parts il.toFinset m (part (insert h il.toFinset) m f) w
    have y : part il.toFinsetᶜ m (part (insert h il.toFinset) m f) = part {h} m f := by
      ext i
      by_cases e : m i = h
      · simp [part,e,t]
      by_cases q : m i ∈ il <;> simp [part,e,q]
    have z : part il.toFinset m (part (insert h il.toFinset) m f) = part il.toFinset m f := by
      ext i
      by_cases q : m i ∈ il <;> simp [part,q]
    rw [y,z] at p
    exact p

theorem revert_tokens (p : ∀ i, z.m (z.m i) = z.m i) (a : il.Nodup)
    (e : il.toFinset = Motor.opened z) :
    Queue.forward (il.map (token false z.m (undo z).row)) = (undo z).forward := by
  rw [compress _ _ _ p a,e]
  have t : part (Motor.opened z) z.m (undo z).row = (undo z).row := by
    ext i
    by_cases h : z.m i ∈ Motor.opened z
    · exact if_pos h
    have b : Arbor.below z i = none := by
      cases r : Arbor.below z i with
      | none => rfl
      | some w =>
        obtain ⟨y,g⟩ := w
        have k : Arbor.below z (z.m i) = Arbor.below z i := by rw [Arbor.below,p]; rfl
        exact (h (Motor.mem_opened.mpr ⟨p _,y,g,k.trans r⟩)).elim
    simp [part,h,undo,b]
  rw [t]
  rfl

end Carry

end
end FastLDMI.Gliding
