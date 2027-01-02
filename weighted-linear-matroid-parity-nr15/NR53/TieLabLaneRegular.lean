import NR53.TieLabLanePoint

/-! Combine the common movement, observations and final normalization. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
variable (y : Trip F)

section

def Trip.charge (B : Board F) (b : NR53.Counts) :=
  Guard.reserve y.setting + Guard.extra y.setting
    (y.t - (view y.x B).live.card) b

structure Regular (y : Trip F) (B : Board F) (amount : ℕ) : Prop where
  endAt : Good y.x y.c y.u y.N B
  prefix_ok : ∃ b, Prefix y.x.1.matrix y.c y.sight (view y.x B) b ∧
    y.t*y.distance ≤ b.area ∧ amount ≤ y.charge B b
  shorter : y.t < y.u^5 → (view y.x B).todo < y.sight.todo

variable (z : Guard.Cell F) {b : NR53.Counts} {n : ℕ}

theorem Trip.regular (w : y.branch = false) (q : Guard.Certified y.focus y.x.1.matrix
    y.c y.interim y.N y.beginAt z b n) : Regular y (y.finished z) n := by
  have g := y.common w
  have p : Prefix y.x.1.matrix y.c y.shifted
      (y.visible (Guard.state z) z.2.1.1.1) b := q.history y.sight.vertices
  obtain ⟨a,j,l⟩ := y.folded _ _ (y.improved _ _ g p) q.closed
  obtain ⟨f,h,o,s,t⟩ := g.begun
  have all := concat (concat h p) j
  refine ⟨y.good_exit _ _ (y.present z q.final) a,⟨_,all,?_,?_⟩,?_⟩
  · change y.t*y.distance ≤ f.area+b.area+0
    rw [o]
    omega
  · have u : Guard.extra y.setting (Guard.released y.focus y.beginAt z)
        ((f.append b).append NR53.Counts.zero) =
        Guard.extra y.setting (Guard.released y.focus y.beginAt z) b := by
      simp [Guard.extra,coins,NR53.Counts.append,NR53.Counts.zero,s,t]
    unfold Trip.charge
    change n ≤ Guard.reserve y.setting + Guard.extra y.setting
      (Guard.released y.focus y.beginAt z) ((f.append b).append NR53.Counts.zero)
    rw [u]
    exact q.amount
  intro small
  exact g.strict _ all.account.sub l (fun e => q.origin small (congrArg Finset.card e))

end

/-! The programmed non-special stage realizes the common ledger. -/
section
variable (e : Guard.Kit F δ) (h : y.side)

def Trip.result := y.finished (e.done (y.point h))
def Trip.use := e.amount (y.point h)

theorem Trip.correct (w : y.branch = false) : Regular y (y.result e h) (y.use e h) :=
  y.regular _ w (e.certified (y.point h))

end

end NR53.Branched.Rescan.Outer
