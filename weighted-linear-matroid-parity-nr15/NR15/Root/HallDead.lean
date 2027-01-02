import NR15.Root.HallSelected

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable (r₀ : Raw K h ρ S U R V e)
include r₀

theorem Raw.silent (g : Light R V (logical K e (incoming e)) H)
    (m : i ∈ V) (z : ¬ Awake V H e i)
    (u : Unseen (domain e i) (weight e i) x) (n : j ∈ H) :
    (K *ᵥ x) (out e j) = 0 := by
  refine r₀.span m u ?_
  intro k p q
  have l : k ∉ H := fun s => z ⟨k,mem_inter.mpr ⟨p,s⟩,q.symm⟩
  have v := g.quiet _ p l _ n
  obtain ⟨a,t⟩ := r₀.nonempty m
  have d := r₀.sep z m n g.sub
  have y : (e j).area ≠ (e k).area := fun h => disjoint_left.mp d t ((h.trans q).symm ▸ t)
  rw [logical,Tilt.col,patchRow,ite_eq_right y] at v
  exact v

theorem Raw.blocked (g : Light R V (logical K e (incoming e)) H)
    (m : i ∈ V) (z : ¬ Awake V H e i)
    (u : Unseen (domain e i) (weight e i) x) :
    ∀ l ∈ litAxes V H e ∪ U, (K *ᵥ x) l = 0 := by
  intro l t
  rcases mem_union.mp t with y|y
  · obtain ⟨j,p,r⟩ := mem_biUnion.mp y
    obtain ⟨q,k,a,b⟩ := lit_iff.mp p
    refine r₀.outline q ?_ ?_ l r
    · intro k n e' w v
      have d := r₀.sep z m (mem_inter.mp a).2 g.sub
      exact r₀.wall _ n _ m ((e'.trans b).symm ▸ d.symm) _ _ v u

    intro j' q' e'
    rcases r₀.reuse g a q' (e'.trans b) with h|h
    · exact r₀.silent g m z u h
    rw [h]
    exact r₀.silent g m z u (mem_inter.mp a).2
  obtain ⟨j,n,d⟩ := r₀.units _ y
  have q := r₀.silent g m z u (g.base n)
  rw [out,d] at q
  exact q

end NR15.Root.Hall
