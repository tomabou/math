import GMP.Epoch.Stock

/-! # Restoring both numerical tables on a new day -/

namespace GMP.Epoch

open GMP.Queries.Digit GMP.Cost GMP.Near.Engine
open GMP.Near.Bins (Snapshot Changes)
open GMP.Near.Pure (Values)
open GMP.Near.Short (Menu)
open GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)

variable {E : Type} {c d k j : ℕ} {f b : Bool}
variable {a : Duo E} {S R : Snapshot E} {v : Values} {e : E}
  {x y : Batch 4} {U V : Menu × Menu}
  {z : a.Active} {w : a.Ready}

variable {o : Stock a x y}

structure Opens (a : Duo E) (x y : Batch 4) (S : Snapshot E) (V U : Menu × Menu)
    (v : Values) (day : ℕ) : Prop where
  first : sizeOfDay day = (U.1.width,U.1.copies)
  second : sizeOfDay day = (U.2.width,U.2.copies)
  left : ∃ b p, Phase x a.l.p.ports a.l.C S V.1 U.1 v b p
  right : ∃ b p, Phase y a.r.p.ports a.r.C S V.2 U.2 v b p

def refresh (a : Duo E) (x y : Batch 4) :=
  x.epoch (a.l.amount x) + y.epoch (a.r.amount y)

def search (a : Duo E) (x y : Batch 4) :=
  x.fee (a.l.amount x) + y.fee (a.r.amount y)

def beginFee (a : Duo E) (x y : Batch 4) :=
  (a.l.amount x+32)*x.amount + (a.r.amount y+32)*y.amount

namespace Stock

attribute [local irreducible] beginEpoch endEpoch probe sizeCode

private theorem total {a b c d e f g i j p : ℕ} (left : a+b ≤ c+d)
    (right : e+f ≤ g+i) (fee : j ≤ p) :
    j+(a+e+1)+1+(b+f) ≤ c+g+(d+i)+(p+2) := by omega

theorem Cold.openDay {day : ℕ} (h : o.Cold S V w) (phase : Opens a x y S V U v day) :
    let z := a.activate (day,w)
    z.1.2 = w.2 ∧ o.Hot S U v z.1 ∧
      z.2 + o.credit v z.1 ≤ o.saved w + refresh a x y + Duo.activationCost := by
  obtain ⟨_,_,l⟩ := phase.left
  obtain ⟨_,_,r⟩ := phase.right
  obtain ⟨left,live,bill⟩ := o.ok.1.begin_spec h.1 l
  obtain ⟨right,work,charge⟩ := o.ok.2.begin_spec h.2 r
  have eq := both_eq (l := a.l.wake) (r := a.r.wake)
    (x := ((U.1.width,U.1.copies),w.1.1)) (z := ((U.2.width,U.2.copies),w.1.2))
    (e := w.2) left right
  rw [← phase.first,← phase.second] at eq
  rw [Duo.activate_eq]
  simp only [Duo.openAt,eq]
  rw [← phase.first] at live bill
  rw [← phase.second] at work charge
  exact ⟨True.intro,⟨live,work⟩,total bill charge (sizeCode.bounded.choose_spec day)⟩

end Stock

end GMP.Epoch
