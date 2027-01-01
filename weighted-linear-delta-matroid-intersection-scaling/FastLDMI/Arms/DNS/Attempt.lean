import FastLDMI.Arms.DNS.Seed
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Complete execution and bounds for the implication algorithm -/

abbrev Proposal (V : Type) := Measured (Seg V × Option (List V))

structure Trial (h : V → V) (B : Matrix V V K) (G : Gauge V) (xs : List V) (k : ℕ)
    (p : Proposal V) : Prop where
  index : Index B xs k G.space p.result.1
  outcome : Outcome h B G p.result.2

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}
variable {C F : Cells V} {w : List V} {E : V → Status V}
variable {A A' : Search V} {v : Status V}
namespace Search


def run (D : Operations V) (m : ℕ) : ℕ → Search V → Proposal V
  | 0,A => ⟨(A.root,none),tick⟩
  | n+1,A =>
    match command D m A with
    | .stop u => ⟨(A.root,u),tick⟩
    | .step A' t =>
      let r := run D m n A'
      ⟨r.result,t+r.time⟩

theorem Ok.run (g : Ok h B G xs k A) (d : Supplies h B G xs k D) (y : A.count G < n) :
    let r := Search.run D G.space.card n A
    Trial h B G xs k r ∧ r.time+reserve xs k r.result.1 ≤ A.charge G xs k+100 := by
  induction n generalizing A with
  | zero => exact (Nat.not_lt_zero _ y).elim
  | succ n ih =>
    have u := g.command d
    rw [Search.run]
    cases b : Search.command D G.space.card A with
    | stop v =>
      rw [b] at u
      refine ⟨⟨g.index,u⟩,?_⟩
      have z := tick_le
      simp only [charge]
      omega
    | step A' t =>
      rw [b] at u
      change Next h B G xs k A A' t at u
      have c := u.count
      obtain ⟨q,r⟩ := ih u.ok (by omega)
      refine ⟨⟨q.index,q.outcome⟩,?_⟩
      have z := u.time
      dsimp only
      omega

def attempt (D : Operations V) (cap : ℕ) (l : List V) (T : Seg V) : Proposal V :=
  let a := openSearch D l T
  let z := run D l.length ((2*cap+3)*l.length).succ a.result
  ⟨z.result,a.time+z.time+steps [.read,.read,.jump,.read,.read,.read,.mul,.add,.read,.mul,
     .add,.read,.jump,.read,.write,.write]⟩

theorem attempt_ok (w : Supplies h B G xs k D) (q : Index B xs k G.space T)
    (a : l.toFinset = G.space) (n : l.Nodup) :
    let z := attempt D G.cap l T
    Trial h B G xs k z ∧ z.time+reserve xs k z.result.1 ≤
      reserve xs k T+200+allowance G k*l.length := by
  have u := open_ok w q a
  have v := open_count w q a n
  have j := open_time w q a n
  have z : G.space.card = l.length := a ▸ List.toFinset_card_of_nodup n
  have t := u.run w (Nat.lt_succ_of_le v)
  rw [z] at t
  obtain ⟨f,g⟩ := t
  refine ⟨⟨f.index,f.outcome⟩,?_⟩
  simp only [attempt,steps,List.length_cons,List.length_nil]
  omega

end Search

end FastLDMI.Arms.DNS
