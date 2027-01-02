import NR15.Flag.QuayDummy

/-! Full partner and label arrays and the paid survey's logical
invariant for a desk with active singleton rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run
open NR15.Tier.Wire.Reader (cabinet)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  (d : Market.Desk F) (gate : ℕ)
  {M : Fold.Panel F}

open Numerical

theorem ordinary (i : NR15.Chart.Axis d.t.pairs) :
    peers d (sideOn d i).val = (sideOn d (i.1,!i.2)).val := by
  have real : d.R.ofAxis (sideOn d i) ∈ others d.R d.f :=
    (d.q.real_part d.c _).mp ⟨i,rfl⟩
  have q : singleAt d (sideOn d i).val = false :=
    Bool.eq_false_iff.mpr fun w => d.private_axis _ ((d.singles_iff _).mp w) real
  rw [peers,tab_in _ _ (sideOn d i).isLt,peerAt,q,ite_eq_right (by decide),installed]
  refine (scatter_off ?_).trans (real_partner d i)
  intro k e b
  obtain ⟨l,m,_⟩ := location_hit d e b
  rw [m] at real
  exact real (by rw [d.c.aux.head _ (d.c.pins.marked l)];exact d.c.pins.marked l)

theorem related (i : Fin d.n) :
    ∃ j : Fin d.n, (names d).1 i.val = j.val ∧ j ≠ i ∧ d.τ.name i = d.τ.name j := by
  cases t : d.τ.name i with
  | inl l =>
    obtain ⟨⟨j,b⟩,rfl⟩ := d.τ.place.surjective i
    simp [Reprice.Task.name] at t
    subst j
    refine ⟨_,ordinary d (l,b),?_,?_⟩
    · exact (layout d.τ).pair.ne (show (l,!b) ≠ (l,b) by cases b <;> simp)
    change _ = d.τ.name (d.τ.place (.inl l,!b))
    simp [Reprice.Task.name]
  | inr l =>
    obtain ⟨u,w⟩ := d.q.filed.named d.c l
    rcases d.τ.pairs i t with e | e
    · have a : i = arm d l := e.trans u.symm
      rw [a]
      exact ⟨_,first d l,(different d l).symm,
        (d.τ.right _).symm.trans (congrArg d.τ.name w.symm)⟩
    have a : i = pin d l := e.trans w.symm
    rw [a]
    exact ⟨_,second d l,different d l,
      (d.τ.left _).symm.trans (congrArg d.τ.name u.symm)⟩

variable {K : Grid F} (s : Window.Stored (dep d) K)
def mounted (K : Grid F) := Fold.Wave.mount (world d) K (names d)

theorem sums : Fold.Wave.Sums d.n (world d) := fun i =>
  d.sums i.val (by rw [d.q.filed.length];exact i.isLt)

include s
theorem closed : Window.Stored (Branched.close (world d) (dep d).1.2) K :=
  ⟨s.grid,s.order,s.depth⟩

theorem profiled : panel d (M:=mounted d K) :=
  ⟨rfl,Fold.Wave.sound d.c.stack (closed d s),sums d,
    Fold.Wave.surface d.c.stack (d.q.raw d.c) (closed d s) (sums d),
    Fold.valid _,Fold.more _,Fold.Track.packed _,related d,serial d⟩

end NR15.Flag.Ordered.Bottom.Pass.Harbor
