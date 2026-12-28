import GMP.Queries.Stack.Layer

/-!
# From a dormant layer to a filled child pool

A supplier consumes the current pool and the common environment,
produces the historical cuts and labeled coordinates, then returns
both shared inputs. Only its live-row cost is multiplied by the
pool length. The cost of generating past cuts is separate.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Guide Active)
open Keys (Bit)

abbrev Supply (A Z : Type) (d : ℕ) := Pool.Data (Item A) × Z →
  Run ((Pool.Data (Item A) × Z) × Anchor.Start A d)

variable {A S Z Y : Type} {a d b u l j p : ℕ} {z : Z} {P : Item A → Prop}
  {E : Bridge.Config} {t : Anchor.Test a d A Y} {rate : ℕ → ℕ}
  {g : Guide A d} {f : Fee} {source : Supply A Z d} {blank : A}

def Provides (source : Supply A Z d) (blank : A) (z : Z) (E : Bridge.Config)
    (P : Item A → Prop) (g : Guide A d) (f : Fee) :=
  ∀ s x, Pool.Valid E.M s x → Legal E.M x → On P x →
    let r := source (s,z)
    r.1.1 = (s,z) ∧ r.2 ≤ f.eval x.card ∧ ∃ q v,
    r.1.2 = ((x.card,E.h),g.scale,q,v) ∧
    Anchor.Admission E g q (Anchor.rows blank d v x.card) ∧
    (Anchor.rows blank d v x.card).map Anchor.strip = x

def enter (blank : A) (a d : ℕ) (t : Anchor.Test a d A Y) (source : Supply A Z d) :
    Stack.Move (Cell (Item A) (Layer a d A S)) Z :=
  fun s =>
  Cost.bind (frame source (split s.1.2,s.1.1,s.2)) fun v =>
  let r := frame (Anchor.wake blank a d t) ((v.1.2,v.2.1),v.2.2,v.1.1)
  (((r.1.1.2.1,link (r.1.2,r.1.1.1)),r.1.1.2.2),r.2)

theorem enter_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate)
    (hs : Checked Bit source) (blank : A) :
    Checked Bit (enter (S := S) blank a d t source) := by
  unfold enter split link
  certify_cost [Anchor.wake_checked sc w blank]

def enterFee (f : Fee) (a d h r j p : ℕ) : Fee :=
  let y := Anchor.wakePrice a d h r j p
  f.join ⟨y,y⟩

theorem enter_spec (w : Works (viewTest t) rate) (pos : 0 < E.F)
    (src : Provides source blank z E P g f) (bounds : Anchor.Bounded g.fuel g.C g.H l j)
    (cost : b ≤ l*p) (u : ℕ) (r : S → Prop) :
    Transition (enter blank a d t source) E.M z z P
      (Pool.Buffered E.M (idle (dormant E t r)))
      (Pool.Buffered E.M (Active E t g b u (Pool.Buffered (E.capacity a) (idle r))))
      (enterFee f a d E.h (rate E.h) j p) := by
  rintro ⟨s,D⟩ x k ⟨pool,⟨h,child⟩⟩ legal live
  obtain ⟨e,time,q,v,out,ad,eq⟩ := src s x pool legal live
  obtain ⟨i,ok,tm⟩ := h.wake w pos ad rfl bounds cost u
  rw [eq] at ok
  simp only [enter,Cost.bind,frame,e,out]
  refine ⟨True.intro,i,⟨pool,paused.mpr ⟨ok,child⟩⟩,?_⟩
  dsimp only at tm
  rw [Nat.add_mul,Nat.one_mul] at tm
  simp only [enterFee,Fee.join,Fee.eval_plus,Fee.eval_add]
  simp only [Fee.eval] at time ⊢
  omega

end GMP.Queries.Stack
