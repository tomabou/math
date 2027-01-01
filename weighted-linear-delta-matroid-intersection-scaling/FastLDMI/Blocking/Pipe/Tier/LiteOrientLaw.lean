import FastLDMI.Blocking.Pipe.Tier.LiteOrient

/-! Local validity of the pending mask justifies the screened page operation. All other pages are reused. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}

variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}

namespace Parcel


theorem low_cost (b : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (cold : X → Option I) (l : Mini I K) (a : X) :
    (low b u p cold l a).cost ≤ 1500*rq.term := by
  let x := b.wipe l.right.bits l.x
  let e := u.spare.headD a
  let z := u.place e u.spare.tail x.value false
  have t := b.wipe_cost l.right.bits l.x
  have y := b.support_cost x.value
  have v := u.place_cost e u.spare.tail x.value false
  have r := orient_cost w.plan z.value p (warm cold e) e (w.plan.ord l.j) (.wipe (some (e,x.value)))
  have h := b.small
  simp only [Zone.H] at h
  simp only [z,e,x] at y v r
  simp only [low,localOps]
  split <;> scalar_charges

theorem bottom_cost (b : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (cold : X → Option I) : Fast (bottom b u p cold) := by
  have h := b.small
  simp only [Zone.H] at h
  apply Fast.short
  rw [bottom]
  split
  next j _ => exact (orient_cost ..).trans (by omega)
  exact (low_cost ..).trans (by omega)

theorem bottom_ok (b : Stage w rq) (h : l₁.Stores M) (z : Bounded w.H s₀.face)
    (cold : X → Option I) (ps : (List (Option I))) :
    Responds w cold ps (.bottom s₀ M)
      (bottom b l₁ (Duty.pack w.H s₀) cold).value := by
  rcases s₀ with ⟨p,f,tr⟩
  cases f with
  | root j =>
    exact ⟨_,rfl,orient_ok h w.plan ⟨p,.root j,tr⟩ cold j.a j.b (.wipe none)⟩
  | inner l a =>
    have n : l.r ⊆ w.H := z
    have e : (Mini.store w.H id l).j = l.j := rfl
    let v := TaskB.mk p (.inner l a) tr
    change Responds _ _ _ _ (low b l₁ (Duty.pack w.H v) cold (Mini.store w.H id l) a).value
    simp only [Responds,rawNext,rawKeys,paidStroke,giveOut,wipeOut,bottomB,bottomBits,
      low,e,screen_ok b n,b.support_ok,h.spare]
    split
    · exact ⟨_,rfl,⟨rfl,h,rfl,rfl,rfl⟩⟩
    let i := M.spare.headD a
    exact ⟨_,rfl,orient_ok (h.place i M.spare.tail l.screen false) w.plan v
      (warm cold i) i (w.plan.ord l.j) (.wipe (some (i,l.screen)))⟩


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

