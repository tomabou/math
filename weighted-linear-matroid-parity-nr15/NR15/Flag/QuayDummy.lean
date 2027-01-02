import NR15.Flag.QuayNames

/-! Fill the two addresses of an exposed dummy pair without
requiring a real-pair identifier for it. -/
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
abbrev UnitId := ↥(d.t.read d.x).live
abbrev pin (l : UnitId d) := d.g l
abbrev arm (l : UnitId d) := d.m (pin d l)
def location (i : ℕ) := if singleAt d i then bossAt d i else d.n
def installed := scatter d.n (location d) id (Study.tags d.t d.x).1
def peerAt (i : ℕ) := if singleAt d i then bossAt d i else installed d i
def peers := tab 0 d.n (peerAt d)
def names := (peers d,(Study.tags d.t d.x).2)

theorem singles (l : UnitId d) : singleAt d (arm d l).val = true :=
  (d.singles_iff _).mpr (Branched.member.mpr ⟨l,notMem_empty _,rfl⟩)
theorem tag (l : UnitId d) :
    bossAt d (arm d l).val = (pin d l).val := by
  rw [physical,Wedge.home,(d.c.aux.single (pin d l) (d.c.pins.marked l)).mate.1,
    d.c.aux.head _ (d.c.pins.marked l)]

theorem location_at (l : UnitId d) :
    location d (arm d l).val = (pin d l).val := by
  rw [location,singles,ite_eq_left rfl,tag]

theorem location_hit {i : Fin d.n} {k : ℕ} (h : k < d.n) (e : i.val = location d k) :
    ∃ l, i = pin d l ∧ k = (arm d l).val := by
  let a : Fin d.n := ⟨k,h⟩
  have w : singleAt d a.val = true := by
    by_contra g
    exact i.isLt.ne (e.trans (ite_eq_right g))
  obtain ⟨l,_,j⟩ := Branched.member.mp ((d.singles_iff _).mp w)
  have q : (arm d l).val = k := congrArg Fin.val j
  exact ⟨l,Fin.ext (e.trans (by rw [← q,location_at])),q.symm⟩

theorem different (l : UnitId d) : arm d l ≠ pin d l := by
  rw [arm,pin,(d.q.filed.named d.c l).1,(d.q.filed.named d.c l).2]
  exact d.τ.diff _

theorem head_free (l : UnitId d) : singleAt d (pin d l).val = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨m,_,e⟩ := Branched.member.mp ((d.singles_iff _).mp h)
  have q : arm d m = pin d l := e
  have b : d.τ.fst (.inr m) = d.τ.snd (.inr l) :=
    (d.q.filed.named d.c m).1.symm.trans (q.trans (d.q.filed.named d.c l).2)
  have y : (Sum.inr m : Ordinary.Name d.t.pairs (d.t.read d.x).live) = Sum.inr l :=
    (d.τ.left _).symm.trans ((congrArg d.τ.name b).trans (d.τ.right _))
  exact different d m (q.trans (congrArg (pin d) (Sum.inr.inj y).symm))

theorem first (l : UnitId d) : peers d (arm d l).val = (pin d l).val := by
  rw [peers,tab_in _ _ (arm d l).isLt,peerAt,singles,ite_eq_left rfl,tag]
theorem second (l : UnitId d) : peers d (pin d l).val = (arm d l).val := by
  rw [peers,tab_in _ _ (pin d l).isLt,peerAt,head_free,ite_eq_right (by decide),installed,
    ← location_at d l]
  apply scatter_on (f:=id) (arm d l).isLt
  intro k u e
  obtain ⟨m,b,w⟩ := location_hit d u ((location_at d l).symm.trans e)
  exact w.trans (congrArg (fun j => (arm d j).val)
    (Sum.inr.inj ((d.τ.right _).symm.trans ((congrArg d.τ.name
      ((d.q.filed.named d.c m).2.symm.trans (b.symm.trans (d.q.filed.named d.c l).2))).trans
        (d.τ.right _)))))

end NR15.Flag.Ordered.Bottom.Pass.Harbor
