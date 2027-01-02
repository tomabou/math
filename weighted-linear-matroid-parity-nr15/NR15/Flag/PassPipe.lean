import NR15.Flag.PassSubmit

/-! The old arm of the next heavy child is at exactly the
previous time, with exactly the old ordinal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {s : Fin N → ℤ} {m : ℕ}
open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)}



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}

variable {G G' : Archive F}
    (z₀ : Schedule b₀ M ℓ e)
    (run : Running b₀ M e y s n G ξ γ ψ t)
    (ext : Extends e t G ξ γ G' ξ' γ')


variable {u₁ : Bool}
open Bundle


def actions (G : Archive F) (u : Bool) := fun t => action (G.2 t) u
def packets (G : Archive F) := fun t => (G.2 t).1.1.1
def outlay (e : Fin L ≃ Fold.Bucket b₀ ℓ) (u : Bool) (j : ℕ) :=
  if b : j < L then budgetAt b₀ (e ⟨j,b⟩).val u else 0
def inputs (e : Fin L ≃ Fold.Bucket b₀ ℓ) (n : ℕ) (u : Bool) (j : ℕ) :=
  if b : j < L then (shade x (Light b₀ (e ⟨j,b⟩).val) u).image
    (fun i => address N n j+i.val) else ∅
def boundary (N n : ℕ) := fun j => address N n j + N

theorem prior_bound (b : t < t₀) : boundary N n t ≤ address N n t₀ := by
  refine le_trans (b:=address N n (t+1)) ?_ (address_mono b)
  rw [address_step,boundary,advance]
  omega

include run
theorem step_data (j : ℕ) (m : j < t) :
    ∃ P, (∀ u, Flow P (packets G j) u (boundary N n j) (actions G u j)) ∧
      Inlet b₀ (e ⟨j,m.trans_le run.segment⟩).val (address N n j) G.1.1 P := by
  obtain ⟨_,d,P,θ,Z,b,_⟩ := run.past ⟨j,m.trans_le run.segment⟩ m
  exact ⟨P,b.flow,b.pack⟩

theorem injective_names (j : ℕ) (m : j < t) :
    Set.InjOn (Bundle.name (packets G j)) (range (Bundle.count (packets G j))) := by
  obtain ⟨_,d,P,θ,Z,b,_⟩ := run.past ⟨j,m.trans_le run.segment⟩ m
  exact b.frame.stores.unique

include z₀ in
theorem coherent (u : Bool) :
    ∃ U, Pipe.Coherent u t (actions G u) U (packets G) (address N n)
      (boundary N n) (outlay e u) (inputs e n u) := by
  choose P p g using step_data run
  let U : Mem Packet := fun j => if m : j < t then P j m else default
  have q (j : ℕ) (m : j < t) : U j = P j m := dite_eq_left m
  refine ⟨U,?_,?_,fun _ _ h _ => prior_bound h,fun _ _ => Nat.le_add_right _ _,?_,?_⟩
  · intro j m; rw [q _ m]; exact p j m u
  · intro j m
    obtain ⟨_,d,P,θ,Z,b,_⟩ := run.past ⟨j,m.trans_le run.segment⟩ m
    rw [outlay,dite_eq_left (m.trans_le run.segment)]
    exact b.charged u
  · intro j m i k h y
    rw [q _ m] at h
    obtain ⟨a,p,l⟩ := (g _ m).old _ _ u h y
    obtain ⟨w,v,rfl⟩ := heavy_time z₀ p
    change w.val+1=j at v
    have z : w.val < t := by omega
    have b := (run.past w z).1
    rw [b,show w.val=j-1 by omega] at l
    exact ⟨by omega,l⟩
  intro j m i k h y
  rw [q _ m] at h
  obtain ⟨f,r,s⟩ := (g _ m).new _ _ u h y
  rw [inputs,dite_eq_left (m.trans_le run.segment)]
  exact mem_image.mpr ⟨f,r,s.symm⟩

end Pass
end Bottom
end NR15.Flag.Ordered
