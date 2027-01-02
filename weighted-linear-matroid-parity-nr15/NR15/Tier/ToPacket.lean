import NR15.Tier.ToCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000
open Vault
variable {S : Table F}
set_option maxRecDepth 4000
open Finset Matrix NR53.Skew NR53.Phys.Uncut NR53.Repair
variable {N J : Matrix (Fin n) (Fin n) F} {h l r : Fin n}
  {w : Work F} {x : Fin n → F} {q : Mem F} {A : Grid F} {color : Fin n → Bool}
  {X : Type} {b : X → Work F} {c : X → ℕ}
  {y : X → Mem F}

def pivotAt (w : Work F) (k : ℕ) :=
  if k = rootAt w then rootAt w
  else if active (cardsAt w k) (atTime w) then rootAt w
  else if localPair (cardsAt w k) then leftAt w k else pins w k

def priceUsing (z : Agenda F) (v : Solo.State F) (p : ℤ) (t : ℕ) (b : Bool) :=
  if b then p + t
  else if active z t then armPrice z p t
  else if localPair z then (branch (front z) v).1 else p

def feeAt (w : Work F) (k : ℕ) :=
  priceUsing (cardsAt w k) (currentState (cardsAt w k) (atTime w)) (prices w k) (atTime w)
    (decide (k = rootAt w))

theorem fee_formula (w : Work F) (k : ℕ) :
    feeAt w k = Chamber.newPrice (decide (k = rootAt w))
      (cardsAt w k) (prices w k) (atTime w) := by
  simp only [feeAt,priceUsing,active_iff,Chamber.newPrice]

theorem fixed_fee : Fixed F (fun p : Work F × ℕ => feeAt p.1 p.2) := by
  have q : Fixed F (fun p : Work F × ℕ => (cardsAt p.1 p.2,atTime p.1)) := by wireStep
  have y : Fixed F (fun p : (Work F × ℕ) × Solo.State F =>
      priceUsing (cardsAt p.1.1 p.1.2) p.2 (prices p.1.1 p.1.2) (atTime p.1.1)
        (decide (p.1.2 = rootAt p.1.1))) := by wireStep
  exact (Fixed.var.pair (q.seq fixed_now)).seq y

def nextPacket (w : Work F) (A : Grid F) : Packet F :=
  let v := headAt w
  ((((v.1.1.1.1,tab 0 (total w) (pivotAt w),fun _ _ => 0,
    tab 0 (total w) (fun k => A 0 (k+1))),tab 0 (total w) (feeAt w)),
    v.1.2.1-atTime w,v.1.2.2.1-atTime w,fun _ => 0),0,fun _ _ => 0)

def finish (w : Work F) : Box F :=
  let g := updateGrid w w.1.1.2.1.1
  let r := updateGrid w w.1.1.2.1.2
  ((nextPacket w g,renew w),(g,r),w.1.1.2.2.1,samples w)

theorem pay_packet (a : I → Work F × Grid F) (b : Budget T)
    (y : ∀ i, (total (a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => nextPacket (a i).1 (a i).2) T := by
  have t : Fixed F (fun p : Work F => total p) := by wireStep
  have r : Fixed F (fun p : Work F × ℕ => pivotAt p.1 p.2) := by wireStep
  have z : Fixed F (fun p : (Work F × Grid F) × ℕ => p.1.2 0 (p.2+1)) := by wireStep
  have v := Paid.input (F:=F) (a:=a) (T:=T)
  have f := v.fst.seq (t.payTab (.int 0) fixed_fee _ b y)
  have g := v.fst.seq (t.payTab (.num 0) r _ b y)
  have h := (Fixed.var.fst.seq t).payTab (.lit 0) z a b y
  have u : Fixed F (fun p : Work F × (Mem ℕ × Mem ℤ) × Mem F =>
      ((((((headAt p.1).1.1.1.1,p.2.1.1,fun _ _ => (0:F),p.2.2),p.2.1.2),
        (headAt p.1).1.2.1-atTime p.1,(headAt p.1).1.2.2.1-atTime p.1,fun _ => 0),0,fun _ _ => 0)
          : Packet F)) := by wireStep
  exact (v.fst.pair ((g.pair f).pair h)).seq (u.paid _ b)

end NR15.Chamber.Desk

