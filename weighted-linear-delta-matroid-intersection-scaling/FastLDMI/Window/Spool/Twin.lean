import FastLDMI.Window.Spool.Payment

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Spool
open MM Queue Session Arms.Dag
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l t : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}
structure Twin (V K : Type) where
  contact : Live V K
  echo : Live V K

namespace Twin

def events (s : Twin V K) := s.contact.events
def turns (s : Twin V K) (b : ℕ) := s.contact.turns b
def main (s : Twin V K) := s.contact.table true
def forms (s : Twin V K) := s.echo.table false
def paid (s : Twin V K) (n b e : ℕ) :=
  bill s.contact n b e + bill s.echo n b e

structure Sync (s : Twin V K) (b : ℕ) : Prop where
  track : s.echo.events = s.events
  clock : s.echo.turns b = s.turns b

structure Busy (c : Bool) (m : V → V) (R : V → Prop)
    (n b : ℕ) (s : Twin V K) : Prop extends Sync s b where
  left : Free c m R n b s.contact
  right : Free c m R n b s.echo

structure Still (c : Bool) (m : V → V) (n b : ℕ) (s : Twin V K) : Prop extends Sync s b where
  left : Home c m n b s.contact
  right : Home c m n b s.echo

variable {p t : Twin V K}

theorem Still.busy (q : Still c m n b t) (R : V → Prop) : Busy c m R n b t :=
  ⟨q.toSync,q.left.free _,q.right.free _⟩

def start (v : Axis V) (B X : Matrix V V K) :=
  let a := Live.start v B
  let x := Live.start v X
  (⟨⟨a.value,x.value⟩,a.cost+x.cost+steps [.read,.read,.read,.read,.read,.read,
    .read,.read,.write,.write,.write]⟩ : Result (Twin V K))

theorem start_ok (v : Axis V) (c : Bool) (m : V → V) (h : 0 < b) (B X : Matrix V V K) (e : ℕ) :
    let z := start v B X
    Still c m v.len b z.value ∧ z.value.events = [] ∧ z.value.main = B ∧ z.value.forms = X ∧
      z.value.turns b = 0 ∧ z.value.paid v.len b (e+600) = 0 ∧
      z.cost ≤ 2*fare v.len b (e+600) 1 0+11 := by
  obtain ⟨a,t,w,l,q,p⟩ := begin_ok true c v m h B e
  obtain ⟨a',t',w',l',q',p'⟩ := begin_ok false c v m h X e
  refine ⟨⟨⟨t'.trans t.symm,l'.trans l.symm⟩,a,a'⟩,t,w,w',l,?_,?_⟩
  · rw [paid,start]; dsimp; rw [q,q',zero_add]
  simp only [start,steps,List.length_cons,List.length_nil]; omega

def step (v : Axis V) (d : MM.Bank) (h : 0 < b) (s : Twin V K) :=
  let a := Session.tick true v d h s.contact
  let x := Session.tick false v d h s.echo
  (⟨⟨a.value,x.value⟩,a.cost+x.cost+steps [.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ :
    Result (Twin V K))

theorem step_ok (q : Busy c m R v.len b t) (cfg : Batched.Batch d ε α N v.len b) :
    let z := step v d cfg.pos t
    let r := Session.rate α ε N
    Still c m v.len b z.value ∧ z.value.events = t.events ∧ z.value.main = t.main ∧
      z.value.forms = t.forms ∧ z.value.turns b = t.turns b+1 ∧
      t.paid v.len b r + z.cost ≤ z.value.paid v.len b r+19 := by
  obtain ⟨a,r,w,l,c⟩ := q.left.step cfg true
  obtain ⟨a',r',w',l',c'⟩ := q.right.step cfg false
  refine ⟨⟨⟨r'.trans (q.track.trans r.symm),l'.trans ((congrArg (·+1) q.clock).trans l.symm)⟩,
    a,a'⟩,r,w,w',l,?_⟩
  simp only [paid,step,steps,List.length_cons,List.length_nil]
  omega

end Twin

end Spool

end
end FastLDMI.Gliding
