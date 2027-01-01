import FastLDMI.Audit.CellOrigin.Ticket
import FastLDMI.Ground.Prepare

/-!
# The initial stripe of the high replay

Its leaves contain points or dense pairs only. Thus even the general
inherited-fork alternative disappears at the actual high entry point.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

namespace Start

def Bare (x : Stripe V K) := ∀ b, ¬ Stored b x

variable [DecidableEq K]

theorem plain (d : Axis V) (p : V → V) (N A : Matrix V V K) (b : Bed V K) (i : V) :
    ¬ Inside b ((Ground.Code.nodes d p N A).val i) := by
  intro h
  simp only [Ground.Code.nodes,tab_val,bind_val,Pulse.read,Pulse.equal,test_val,ref_val,
    Pulse.join,eval,decide_eq_true_eq] at h
  split at h <;> cases h

private theorem issued (d : Axis V) (p : V → V) (D : Finset V) (x : Stripe V K)
    (N B : Matrix V V K) (a b c r z : ℕ) :
    let q := Ground.Code.prices d D x.q
    let t := Ground.Code.nodes d p N B
    Bare (Stripe.mk x.m q.val t.val) ∧ Written d q ∧ Written d t ∧ q.time + t.time ≤
      a+1+(b+1+(c+1+(r+1+(z+1+(2+(q.time+1+(t.time+1+(2+(2+1))))))))) := by
  refine ⟨?_,tab_written _ _,tab_written _ _,?_⟩
  · rintro u ⟨i,h⟩;exact plain d p N B u i h
  omega

theorem prepared (d : Axis V) (p : V → V) (A : Matrix V V K) (D : Finset V) (x : Stripe V K) :
    let b := Ground.Code.prepare d p A D x
    let y := b.val.stripe
    let q := Ground.Code.prices d D x.q
    let t := Ground.Code.nodes d p b.val.basis b.val.matrix
    Bare y ∧ y.m = x.m ∧ Written d q ∧ y.q = q.val ∧
      Written d t ∧ y.nodes = t.val ∧ q.time + t.time ≤ b.time := by
  simp only [Ground.Code.prepare,bind_time,bind_val,ref_time,ref_val,true_and]
  exact issued d p D x _ _ _ _ _ _ _

end Start

end
end FastLDMI.Audit.CellOrigin
