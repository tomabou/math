import NR15.Tier.QuAgree
import NR15.Tier.QtLoad
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
variable {F : Type} [Field F] [DecidableEq F] {J : Type*} {U : J → ℝ}
variable {u : Supply F} {live : Mem Bool} {n : ℕ}

open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
open Matrix Skew
open scoped Classical
variable {k : ℕ} {q : Schedule u.1.1 u k} {L : Set (Fin u.1.1)} {part : Rescan.Period.Partition u.1.1}
  {P : FamilyOut F (Fin u.1.1)}
  {A₀ : Wedge.Ext F (Fin u.1.1 → F) ≃ₗ[F] Wedge.Ext F (Fin u.1.1 → F)}
  {Θ : Fin u.1.1 → Tagged F (Fin u.1.1) (Fin u.1.1)}
  {d₀ : Fin u.1.1 → Option (Fin u.1.2.1)}
  {A : Form F (Fin u.1.1 → F)} {f : Fin u.1.1 → ℤ}

open Segments
variable {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector} {r : Rack F}

def links (q : Schedule u.1.1 u k) (part : Rescan.Period.Partition u.1.1)
    (d₀ : Fin u.1.1 → Option (Fin u.1.2.1)) (x : part.Tops) :
    Option (Option (Fin (2*k))) :=
  (d₀ x.val).map (fun t => some (q.index t))

def reg (u : Supply F) (r : Rack F) (k : ℕ) : Packing.Register F :=
  (((shade u.1.1 u).card + 2*k + 1,u.1.1),(run u u.1.2.1).2.1,r.2.2)

namespace Port
variable (c : Port q β Y u.1.2.1 part L P A₀ Θ d₀)
include c

theorem top_links [NeZero u.1.1] :
    Packing.FamilyLinks (part.active L) (q.forest none) (Fast.links q part d₀) := by
  refine ⟨fun _ => Bonds.alive q.lined,?_,?_⟩
  · intro j _ y s
    obtain ⟨i,_,r⟩ := Option.map_eq_some_iff.mp s
    subst y
    exact Bonds.below
  intro j e l s d y z b a
  obtain ⟨i,i₀,r⟩ := Option.map_eq_some_iff.mp b
  obtain ⟨w,w₀,t⟩ := Option.map_eq_some_iff.mp a
  subst y z
  apply Bonds.apart q.lined
  apply q.marked_apart
  rw [← Finset.disjoint_coe,(c.clerk j e).past i i₀ |>.2,(c.clerk l s).past w w₀ |>.2]
  exact Context.disjoint _ _ d

set_option maxHeartbeats 1100000 in
theorem top_join [NeZero u.1.1] (d : Displays u live L)
    (p : payline u u.1.2.1 = (f : Fin u.1.1 → ℤ))
    (g : Legal f (voice u) A)
    (be : r.2.2.2 = β)
    (a₀ : ∀ i : Fin u.1.1, slot u u.1.2.1 i = leafPtr i → r.2.2.1 i.val = leafPtr i)
    (k₀ : ∀ (i : Fin u.1.1) (w : Fin u.1.2.1), slot u u.1.2.1 i = (true,w.val,0) →
      r.2.2.1 i.val = q.ptr w) :
    Packing.Junction (stock u live).board (reg u r k) (2*u.1.2.1) (q.forest none)
      (ports part f A) (part.active L) f (voice u) A
      (fun j : part.Tops => Θ j.val) (payline u 0) (fun j : part.Tops => cell u u.1.2.1 j.val)
      (Packing.refOf (Z:=q.forest none) (ports part f A) (part.active L) (Fast.links q part d₀)) := by
  have ready : Packing.Ready (stock u live).board (ports part f A) (part.active L) :=
    c.toContext.top_ready d
  have s : u.1.1 ≤ (q.forest none).N := by rw [q.width];omega
  refine ⟨?_,s,s,q.size.symm,
    c.top_links.tabulate (Packing.reads ..) ready,fun i => congrFun p i,?_,
    ⟨fun j e => (c.clerk j e).zero,
      fun j e _ _ _ _ v => ((c.toContext.top_star (A:=A) p j e).bound v).1,
      g.zero_slack,fun j e => (c.clerk j e).priced,fun i _ j _ v => Context.disjoint i j v⟩,
    fun j e => (c.clerk j e).unit, c.toContext.top_star p,?_⟩
  · erw [shade_rows]
    change _ ≤ q.volume
    rw [q.size]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · intro i
    erw [((stock u live).board_read i).2.2]
    rfl
  intro v a B e
  subst f
  have eb : Set.EqOn β B (occupied u.1.2.1) := by rw [← be];exact e.symm
  have z := (c.strong _ a).full eb _ _ Matches.all _ (a₀ _) (k₀ _)
  erw [c.layout.strand]
  erw [Packing.refOf_tip a]
  change Supplies _ _ _ _ _ _ _ ((shade u.1.1 u).card + 2*k + 1) B
  rw [← q.size,Fast.links]
  unfold Schedule.target at z
  cases l : d₀ ((ports part (payline u u.1.2.1) A).tag v).val <;> erw [l] at z <;> exact z

end Port
end NR53.Recovery.Mid.Fir.Fast
