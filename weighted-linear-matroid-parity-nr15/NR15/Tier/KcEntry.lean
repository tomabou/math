import NR15.Tier.KbSize
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {F : Type} [Field F] [DecidableEq F] {J : Type*} {U : J → ℝ}
variable {u : Supply F} {live : Mem Bool} {n : ℕ}

open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
open Matrix Skew
open scoped Classical
variable {h : Plan u.1.1 u} {L : Set (Fin u.1.1)} {part : Rescan.Period.Partition u.1.1}
  {P : FamilyOut F (Fin u.1.1)}
  {A₀ : Wedge.Ext F (Fin u.1.1 → F) ≃ₗ[F] Wedge.Ext F (Fin u.1.1 → F)}
  {Θ : Fin u.1.1 → Tagged F (Fin u.1.1) (Fin u.1.1)}
  {d₀ : Fin u.1.1 → Option (Fin u.1.2.1)}
  {A : Form F (Fin u.1.1 → F)} {f : Fin u.1.1 → ℤ}


def Displays (u : Supply F) (live : Mem Bool) (L : Set (Fin u.1.1)) :=
  ∀ i : Fin u.1.1, live i.val = true ↔ i ∈ L

namespace Context
variable (c : Context h u.1.2.1 part L P A₀ Θ d₀)
include c

theorem top_links [NeZero u.1.1] :
    Packing.FamilyLinks (part.active L) (h.forest none) (refs part d₀) := by
  refine ⟨fun _ => alive h.laminar,?_,?_⟩
  · intro j e y s
    obtain ⟨i,rfl,_,v⟩ := c.past j e y s
    exact Fir.below
  intro j e k s d y z b q
  obtain ⟨i,rfl,_,v⟩ := c.past j e y b
  obtain ⟨l,rfl,_,a⟩ := c.past k s z q
  apply apart h.laminar
  rw [←Finset.disjoint_coe,v,a]
  exact disjoint _ _ d

theorem top_ready (d : Displays u live L) :
    Packing.Ready (stock u live).board (ports part f A) (part.active L) := by
  refine ⟨rfl,?_,?_,?_,Subtype.val_injective⟩
  · intro i
    exact ((stock u live).board_read i).1.trans (c.layout.labels i)
  · intro i
    exact (congrArg (· = true) ((stock u live).board_read i).2.1).to_iff.trans
      ((d i).trans (c.layout.inside c.whole i).symm)
  have t : (fun i : Fin u.1.1 => (stock u live).board.row i.val) = color u :=
    funext fun i => ((stock u live).board_read i).2.2
  erw [t]
  exact c.layout.thin

theorem top_star (p : payline u u.1.2.1 = (f : Fin u.1.1 → ℤ))
    (j : part.Tops) (e : j ∈ part.active L) :
    Realizes f (voice u) (forget (Θ j.val)) (virtuals (ports part f A) j) := by
  rw [leaves_set,c.layout.strand]
  subst f
  exact c.star Matches.all j e

set_option maxHeartbeats 1000000 in
theorem top_join [NeZero u.1.1] (d : Displays u live L)
    (p : payline u u.1.2.1 = (f : Fin u.1.1 → ℤ))
    (g : Legal f (voice u) A) :
    Packing.Junction (stock u live).board (stock u live).register u.1.2.1 (h.forest none)
      (ports part f A) (part.active L) f (voice u) A
      (fun j : part.Tops => Θ j.val) (payline u 0) (fun j : part.Tops => cell u u.1.2.1 j.val)
      (Packing.refOf (Z:=h.forest none) (ports part f A) (part.active L) (refs part d₀)) := by
  have r : Packing.Ready (stock u live).board (ports part f A) (part.active L) := c.top_ready d
  have s : u.1.1 ≤ (h.forest none).N := by
    rw [Plan.forest,Fir.width]
    omega
  refine ⟨?_,s,s,stock_volume h live,
    c.top_links.tabulate (Packing.reads ..) r,fun i => congrFun p i,?_,
    ⟨fun j e => (c.clerk j e).zero,
      fun j e _ _ _ _ q => ((c.top_star (A:=A) p j e).bound q).1,
      g.zero_slack,fun j e => (c.clerk j e).priced,fun i _ j _ v => disjoint i j v⟩,
    fun j e => (c.clerk j e).unit, c.top_star p,?_⟩
  · erw [shade_rows,Plan.forest,Fir.size]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · intro i
    erw [((stock u live).board_read i).2.2]
    rfl
  intro v a B e
  subst f
  have z := c.next (f:=payline u u.1.2.1) (A:=A) e _ a
  erw [Packing.refOf_tip a]
  change Supplies _ _ _ _ _ _ _ (stock u live).volume B
  rw [stock_volume h live,refs]
  unfold Plan.target at z
  cases r : d₀ ((ports part (payline u u.1.2.1) A).tag v).val <;> erw [r] at z <;> exact z

end Context
end NR53.Recovery.Mid.Fir
