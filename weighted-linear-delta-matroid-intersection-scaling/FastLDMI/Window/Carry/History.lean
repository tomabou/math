import FastLDMI.Window.Carry.Pack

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

def Current (F : Finset V) (m : V → V) (a : Slot V K) :=
  a.zone = family m a.hub ∧ m a.hub = a.hub ∧ (a.rise = true ↔ a.hub ∈ F)

def Past (F : Finset V) (m : V → V) (a : Slot V K) :=
  (a.rise = true → ∀ i ∈ a.zone, i ∈ F ∧ m i = m a.hub) ∧
  (a.rise = false → ∀ i ∉ F, ∀ j ∉ F, m i = m j → (i ∈ a.zone ↔ j ∈ a.zone))

theorem fits (s : Closed m (· ∈ E)) (r : F ⊆ E)
    (a : Current E m a₀) (p : Past F m p₀) : Queue.compatible a₀ p₀ := by
  intro j
  split
  · rename_i h
    intro i k u w
    have y := p.1 (j.symm.trans h)
    rw [a.1,family_mem,family_mem,(y i u).2,(y k w).2]
  rename_i h
  have e (i : V) (t : i ∈ a₀.zone) : m i = a₀.hub :=
    family_mem.mp (a.1 ▸ t)
  have v (i : V) (t : i ∈ a₀.zone) : i ∉ F := by
    intro z
    exact h (a.2.2.mpr ((s ((e i t).trans a.2.1.symm)).mp (r z)))
  intro i k u w
  exact p.2 (by simpa [← j] using h) _ (v _ u) _ (v _ w) ((e _ u).trans (e _ w).symm)

theorem present (s : Closed m (· ∈ E)) (a : Current E m a₀) : Past E m a₀ := by
  refine ⟨?_,?_⟩
  · intro h i e
    have v : m i = m a₀.hub := (family_mem.mp (a.1 ▸ e)).trans a.2.1.symm
    exact ⟨(s v).mpr (a.2.2.mp h),v⟩
  intro h i p j q e
  rw [a.1,family_mem,family_mem,e]

variable (z₀ : Tier.Move P Y x L D u θ)
include z₀

theorem remains (r : F ⊆ full D) (a : Past F x.m a₀) :
    Past (full D) (move P.mate x D u).m a₀ := by
  refine ⟨?_,?_⟩
  · intro h i e
    obtain ⟨y,w⟩ := a.1 h i e
    have v := r y
    have q := (Gain.old_full z₀ w).mp v
    exact ⟨v,by rw [Gain.no_open z₀ v, Gain.no_open z₀ q,Patch.refine z₀ w]⟩
  intro h i p j q e
  apply a.2 h i (mt (fun y => r y) p) j (mt (fun y => r y) q)
  apply z₀.single (Gain.mem_full.not.mp p)
  apply z₀.rename_iff.mp
  by_contra t
  exact (Patch.pending z₀).apart t e

end Carry

end
end FastLDMI.Gliding
