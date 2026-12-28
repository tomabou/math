import GMP.Queries.Stack.Scan
import GMP.Queries.Stack.Descend

/-!
# One numerical change without reopening the current layer

Process its thresholds in the old environment. Then advance the
child, passing that environment forward exactly once.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Node Guide Active Threshold)
open Keys (Bit)

abbrev Generate (Z : Type) := Z → Run (Z × Table)

variable {A S Z Y : Type} {a d b u v c k m : ℕ} {E : Bridge.Config}
  {t : Anchor.Test a d A Y} {rate : ℕ → ℕ} {R Q : Cache (Item A) S}
  {g h : Guide A d} {p : Action (Item A) S Z} {z z' : Z} {P : Item A → Prop}
  {gen : Generate Z} {child : Stack.Move S Z} {f : Fee}

structure Issued (gen : Generate Z) (z : Z) (g h : Guide A d) (k m : ℕ) : Prop where
  back : (gen z).1.1 = z
  cost : (gen z).2 ≤ k
  count : (gen z).1.2.1 ≤ m
  fits : Fits g.C g.fuel (records (gen z).1.2 (gen z).1.2.1)
  next : Changes (adjust g (records (gen z).1.2 (gen z).1.2.1)) h

def issue (blank : A) (a d : ℕ) (t : Anchor.Test a d A Y) (p : Action (Item A) S Z)
    (gen : Generate Z) : Stack.Move (Node a d A S) Z :=
  fun s =>
  Cost.bind (frame gen s) fun r =>
  let l := scan (Anchor.cut blank a d t p) (r.2.2,push (r.1,r.2.1))
  (pop l.1,l.2)

theorem issue_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate)
    (hp : Checked Bit p) (hg : Checked Bit gen) (blank : A) :
    Checked Bit (issue blank a d t p gen) := by
  unfold issue push pop
  certify_cost [scan_checked (Anchor.cut_checked sc w blank hp)]

def issueFee (h k m : ℕ) : Fee := ⟨k+2+m*(Anchor.cutPrice h+4),0⟩

theorem issue_spec (w : Works (viewTest t) rate) (pos : 0 < E.F) (blank : A)
    (ch : Funded p (Legal (E.capacity a)) (held z R) c)
    (price : Bridge.debit a (rate E.h) c u+9 ≤ b)
    (genOK : Issued gen z g h k m) (P : Item A → Prop) :
    Transition (issue blank a d t p gen) E.M z z P
      (Active E t g b u R) (Active E t h b u R) (issueFee E.h k m) := by
  intro s x j start l _
  have init : Active E t g b u (held z R) (push (s,z)) x j := push_iff.mpr ⟨rfl,start⟩
  obtain ⟨_,i,end₀,tm⟩ := loop_spec w pos blank ch price init l genOK.fits
  obtain ⟨y,le,done⟩ := genOK.next.apply end₀
  obtain ⟨back,active⟩ := pop_iff.mpr done
  simp only [issue,Cost.bind,frame,genOK.back,scan]
  refine ⟨back,y,active,?_⟩
  have p := genOK.cost
  have q := Nat.mul_le_mul_right (Anchor.cutPrice E.h+4) genOK.count
  simp only [issueFee,Fee.eval,Nat.mul_zero,Nat.add_zero]
  omega

def delta (blank : A) (a d : ℕ) (t : Anchor.Test a d A Y) (p : Action (Item A) S Z)
    (gen : Generate Z) (child : Stack.Move S Z) : Stack.Move (Node a d A S) Z :=
  fun s => Cost.bind (issue blank a d t p gen s) (descend A a d child)

theorem delta_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate) (hp : Checked Bit p)
    (hg : Checked Bit gen) (hc : Checked Bit child) (blank : A) :
    Checked Bit (delta blank a d t p gen child) :=
  .pipe (issue_checked sc w hp hg blank) (descend_checked _ _ _ hc)

def nextFee (h k m N : ℕ) (f : Fee) : Fee :=
  ⟨(issueFee h k m).fixed+f.eval N+1,0⟩

theorem delta_spec (w : Works (viewTest t) rate) (pos : 0 < E.F) (blank : A)
    (ch : Funded p (Legal (E.capacity a)) (held z R) c)
    (price : Bridge.debit a (rate E.h) c u+9 ≤ b)
    (genOK : Issued gen z g h k m)
    (move : Transition child (E.capacity a) z z' P R Q f) (funds : v+f.each ≤ u) :
    Transition (delta blank a d t p gen child) E.M z z' P (Active E t g b u R)
      (Active E t h b v Q) (nextFee E.h k m (E.limit a) f) := by
  intro s x j start l lives
  obtain ⟨back,i,after,time⟩ := issue_spec w pos blank ch price genOK P s x j start l lives
  obtain ⟨e,n,done,tm⟩ := descend_spec w pos move funds h b _ _ _ after l lives
  have e₀ : (issue blank a d t p gen (s,z)).1 = ((issue blank a d t p gen (s,z)).1.1,z) :=
    Prod.ext rfl back
  simp only [delta,Cost.bind]
  rw [e₀]
  refine ⟨e,n,done,?_⟩
  simp only [nextFee,issueFee,Fee.eval,Fee.through,Nat.mul_zero,Nat.add_zero] at time tm ⊢
  omega

end GMP.Queries.Stack
