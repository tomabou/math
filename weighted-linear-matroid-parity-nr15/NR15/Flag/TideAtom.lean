import NR15.Flag.Tide
/-! Every pullback is block diagonal over the physical cells
visible at that time and preserves the original colouring. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}





open Pale
variable {a : Alt A} {Y Y' : Publication F N L} {E E' : Pullback F N}



namespace Tide
variable (e : Tide x A τ f pay s Y a E 0)
    (w : Level.Sound N x) {b : ℤ} {Z : Fin N → F}

include e w
theorem atom_support (g : ℕ) (i j : Fin N) (h : E g (axis F i) j ≠ 0) :
    s j = s i ∧ ∀ t ≤ g, ∀ u, i ∈ Level.cell x t u → j ∈ Level.cell x t u := by
  let bound := ∑ i : Fin N, Level.depth x i.val
  induction g using WellFounded.induction (measure (fun g => bound-g)).wf generalizing i j with
  | h g ih =>
    by_cases d : Level.depth x i.val ≤ g
    · rw [e.stop _ (Nat.zero_le _) _ d] at h
      have m : j=i := by by_contra z;exact h (by simp [axis,z])
      subst j
      exact ⟨rfl,fun _ _ _ p => p⟩
    have l : g < Level.depth x i.val := lt_of_not_ge d
    have stop : Level.depth x i.val ≤ bound :=
      single_le_sum (f:=fun i : Fin N => Level.depth x i.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have y : (measure (fun g => bound-g)).rel (g+1) g := by
      change bound-(g+1) < bound-g
      omega
    obtain ⟨U,H,tU,D,R,p,h₀,P,T,z,q,r,k,_⟩ :=
      e.step _ (Nat.zero_le _) ⟨i,l⟩
    have g₀ : g < Level.depth x (R.hub (R.ofAxis i)).val := by
      rw [← r.slice.active r.data,R.own]
      exact (r.slice.active r.data _).mpr l
    rw [k,LinearMap.comp_apply,Shadow.back,offset_axis,map_add,map_smul,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Pi.neg_apply] at h
    by_cases p₀ : E (g+1) (axis F i) j = 0
    · rw [p₀,zero_add] at h
      have u := (z.shear.same i (neg_ne_zero.mp (left_ne_zero_of_mul h))).2
      obtain ⟨c,v⟩ := ih _ y _ _ (right_ne_zero_of_mul h)
      refine ⟨c.trans u,?_⟩
      intro t b m l₀
      apply v t (b.trans (Nat.le_succ _)) m
      exact Level.lower_set w.own w.order l₀ ((r.slice.agrees g₀.le).mpr rfl) b
        ((r.slice.agrees g₀.le).mpr (R.own _))
    obtain ⟨c,v⟩ := ih _ y _ _ p₀
    exact ⟨c,fun t b => v t (b.trans (Nat.le_succ _))⟩

theorem solid_at (g : ℕ) (h : solid s b Z) : solid s b (E g Z) :=
  h.through (fun _ _ m => (e.atom_support w _ _ _ m).1)

theorem zone_at (le : t ≤ g) (h : Z ∈ zone F (Level.cell x t i)) :
    E g Z ∈ zone F (Level.cell x t i) := by
  have u : zone F (Level.cell x t i) ≤ (zone F (Level.cell x t i)).comap (E g) := by
    apply TF.zone_le
    intro j p
    exact zone_iff.mpr (fun _ m => (e.atom_support w _ _ _ m).2 t le i p)
  exact u h

end Tide
end NR15.Flag.Ordered

