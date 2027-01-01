import FastLDMI.Window.Carry.Factor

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

def token (flag : Bool) (m : V → V) (f : V → K) (h : V) : Slot V K :=
  ⟨h,family m h,strip (family m h) (pending m f).rate,flag⟩

theorem legal (a : m h = h) (f : V → K) (flag : Bool) :
    (token flag m f h).legal := by
  refine ⟨family_mem.mpr a,by simp [token,strip,pending,Decision.rate,a],?_⟩
  intro j n
  by_contra p
  exact n (by simp [token,strip,show j ∉ family m h from p])

theorem nest (flag : Bool) (m : V → V) (f : V → K) (h k : V) :
    Queue.compatible (token flag m f h) (token flag m f k) := by
  have w (a b : V) : (token flag m f a).covers (token flag m f b) := by
    intro i j t p
    rw [show (token flag m f a).zone = family m a from rfl,
      family_mem,family_mem,family_mem.mp t,family_mem.mp p]
  intro _
  split <;> exact w _ _

theorem sound (flag : Bool) (f : V → K) (g : ∀ h ∈ il, m h = h) :
    Sound (il.map (token flag m f)) := by
  refine ⟨?_,?_⟩
  · intro a y
    obtain ⟨h,p,rfl⟩ := List.mem_map.mp y
    exact legal (g h p) _ _
  apply List.pairwise_map.mpr
  exact List.pairwise_of_forall (fun i j => nest flag m f i j)

theorem level (flag : Bool) (m : V → V) (f : V → K) (a : il.Nodup) (i : V) :
    Queue.mass (il.map (token flag m f)) i = if m i ∈ il then 1 else 0 := by
  induction il with
  | nil => rfl
  | cons h il ih =>
    obtain ⟨t,b⟩ := List.nodup_cons.mp a
    rw [List.map_cons,Queue.mass_cons,ih b]
    by_cases e : m i = h <;> simp [token,family_mem,e,t]

theorem room (flag : Bool) (f : V → K) (a : il.Nodup) (g : ∀ h ∈ il, m h = h) :
    Room (il.map (token flag m f)) 1 :=
  ⟨sound flag f g,fun i => by rw [level _ _ _ a];split <;> omega⟩

theorem one_token (flag : Bool) (m : V → V) (f : V → K) (h : V) :
    (token flag m f h).forward = (pending m (part {h} m f)).forward := by
  rw [Slot.forward,Decision.forward]
  congr 1
  ext i j
  simp only [token,strip,family_mem,Decision.mix,pending,Decision.rate,part,
    mem_singleton,of_apply]
  split_ifs <;> grind

end Carry

end
end FastLDMI.Gliding
