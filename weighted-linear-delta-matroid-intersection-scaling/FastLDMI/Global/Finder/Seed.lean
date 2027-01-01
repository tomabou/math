import FastLDMI.Global.Finder.Board

/-! # Canonical coordinate labels for leaves and for masked subtrees -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


def seed (K : Type) [Field K] (k : V) (idle : Bool) : Record V K where
  indices := if idle then {k} else univ
  height i := if i = k then 0 else 1
  vector := Matrix.of (Star.unitVec K)
  pick i := if i = k then ∅ else univ

variable {idle : Bool} {i : V} {v : Arms.Point k K}

theorem seed_board (K : Type) [Field K] (k : V) (idle : Bool) : Board k (seed K k idle) := by
  have c : k ∈ (seed K k idle).indices := by cases idle <;> simp [seed]
  refine ⟨c,?_,?_,?_,?_,rfl,?_⟩
  · intro i _; by_cases e : i = k <;> simp [seed,e]
  · intro i _ w v
    have z : w = 0 := by simp only [seed] at v; split at v <;> omega
    exact ⟨k,c,by simp [z,seed]⟩
  · intro y; exact ⟨y,fun i _ => Star.unit_dot ..⟩
  · intro i _ n
    simp [seed,Star.delta,n]
  intro i _
  have h : (univ : Finset V) ≠ ∅ := nonempty_iff_ne_empty.mp ⟨k,mem_univ _⟩
  by_cases e : i = k <;> simp [seed,e,h]

theorem seed_read (p : Board k (seed K k idle)) (j : ↥(seed K k idle).indices) (r : V → K) :
    (p.flag.arm j).reads r ↔ r j.val ≠ 0 := by
  change r ⬝ᵥ Star.unitVec K j.val ≠ 0 ↔ _
  rw [Star.dot_unit]

theorem Firm.vacuum (u : Firm k S) (a : W ∅) :
    proposal k S W ∅ ⟨_,_,coord_plane _,vertical_ray _ _⟩ :=
  ⟨a,u.legal,u.empty⟩

theorem Firm.empty_read (u : Firm k S) (a : proposal k S W ∅ v) :
    v.reads r ↔ r k ≠ 0 := by
  rw [proposal_same a (u.vacuum a.1)]
  change r ⬝ᵥ Star.unitVec K k ≠ 0 ↔ _
  rw [Star.dot_unit]

theorem Firm.blank_exact (u : Firm k S) (a : W ∅)
    (b : ∀ d, W d → S.legal d → d = ∅) :
    (seed_board K k true).exact S W := by
  let p := seed_board K k true
  have j (i : ↥(seed K k true).indices) : i.val = k := mem_singleton.mp i.property
  have e (i) : p.flag.support i = ∅ := (p.empty _ i.property).mpr (j i)
  constructor
  · intro i
    rw [e]
    exact ⟨_,u.vacuum a⟩
  · intro d x h r t
    have z := b d h.1 h.2.1
    subst d
    exact ⟨p.blank,(seed_read p _ _).mpr ((u.empty_read h).mp t)⟩
  · intro i x h r _
    rw [e] at h
    rw [u.empty_read h,seed_read,j]
  intro i d x n v r _
  exact (n.2 (by rw [b _ v.1 v.2.1]; exact empty_subset _)).elim

theorem Firm.forbidden (u : Firm k S) :
    (seed_board K k true).exact S (· ⊆ ∅) :=
  u.blank_exact Subset.rfl (fun _ w _ => subset_empty.mp w)

end
end FastLDMI.Global.Finder
