import GMP.Queries.Stack.Advance

/-!
# Access restricted to calendar dates

A layer can be opened at the beginning of one of its own
intervals. A layer in the interior can still be updated, queried
or retired. In particular its opening routine need never insert
the thresholds that were issued since that opening.
-/

namespace GMP.Queries.Epoch

open GMP.Cost Stack Keys.Index Net
open GMP.Structures.Mutations (Funded)
open Anchor (Item Guide)

structure Usable {X S Z Y : Type} (d : Device X S Z Y) (h : Status X S)
    (z : Z) (P : X → Prop) (start : Prop) : Prop where
  reserve : Prepared d.reserve h.M z h.dormant h.cost.reserve
  wake : start → Transition d.wake h.M z z P h.off h.on h.cost.wake
  retire : Transition d.retire h.M z z P h.on h.off h.cost.retire
  update : Funded d.update (Legal h.M) (held z h.on) h.cost.update

variable {X S Z Y : Type} {t t' : Prop} {z z' : Z}

theorem usable {d : Device X S Z Y} {h : Status X S} {P : X → Prop}
    (r : Runs d h z P) : Usable d h z P t :=
  ⟨r.reserve,fun _ => r.wake,r.retire,r.update⟩

theorem Usable.renew {d : Device X S Z Y} {h l : Status X S} {P : X → Prop}
    {shift : Z → Run Z} {c : ℕ} (u : Usable d h z P t) (v : Usable d l z' P t')
    (ok : t') (m : h.M = l.M) (e : h.dormant = l.dormant)
    (move : (shift z).1 = z') (tm : (shift z).2 ≤ c) :
    Transition (Stack.renew d.retire shift d.wake) h.M z z' P h.on l.on
      (replacement h.cost.retire l.cost.wake c) := by
  apply u.retire.renew move tm
  have eq : h.off = l.off := by rw [Status.off,Status.off,m,e]
  rw [eq,m]
  exact v.wake ok

variable {A I : Type} {a d c i j r e : ℕ} {D : Code A Z Y a d}
  {H : Device (Item A) S Z I} {rate : ℕ → ℕ}
  {k k' : Terms} {E : Bridge.Config} {g g' : Guide A d}
  {P : Item A → Prop} {h l : Status (Item A) S} {f : Fee}

theorem Usable.attach (child : Usable H h z P t)
    (w : Works (viewTest D.test) rate) (size : h.M = E.capacity a)
    (pay : h.cost.retire.each ≤ k.bypass) (down : t' → t) (pos : 0 < E.F)
    (hdr : Sized D.header z E k.header)
    (op : t' → Provides D.supply D.blank z E P g k.supply)
    (scans : Anchor.Bounded g.fuel g.C g.H k.branch k.factor) :
    Usable (Stack.attach D H) (status D E g k (rate E.h) h) z P t' := by
  obtain ⟨reserve,wake,retire,update⟩ := child
  unfold Status.off at wake retire
  rw [size] at reserve wake retire update
  exact ⟨prepare_spec w hdr reserve D.blank,
    fun i => begin_spec w pos (op i) scans (le_refl (k.branch*k.unit)) k.bypass (wake (down i)),
    end_spec w pos retire pay D.blank g _,
    both_spec (drive_spec w pos D.blank update g _ _)⟩

end GMP.Queries.Epoch
