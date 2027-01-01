import FastLDMI.Audit.CellOrigin.Bundle
import FastLDMI.Audit.CellOrigin.Ground
import FastLDMI.Audit.CellOrigin.Readout

/-!
# Closed saved data at the high entry point

For an actual initial stripe, no inherited-bed alternative is needed.
Every event obtained by a later unroll of the returned tree has a
two-reference ticket for the same private backing table.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}
open Replay Isolated Buffer Shear

/-- The ticket is accounted for inside the clock c. Its two arrays have
an explicit issuance proof and no field callback in their representation. -/
def Recorded (d : Axis V) (X : Matrix V V K) (y : Stripe V K) (c : ℕ) (b : Bed V K) :=
  ∃ (t : ℕ) (r : Ticket V), Ticket.Issued d y t r ∧ t+7 ≤ c ∧
    Ticket.decode X r = b

def Covers (d : Axis V) (X : Matrix V V K) (y : Stripe V K) (u : Store V K) (c : ℕ) :=
  ∀ b, Stored b (Unroll.stripe u) → Recorded d X y c b

theorem covers {d : Axis V} {X : Matrix V V K} {y z : Stripe V K} {t n c : ℕ}
    (clean : Start.Bare y) (h : History d X y n z t) (b : t ≤ c) :
    Covers d X y (base X z) c := by
  intro a w
  obtain ⟨_,r,p,_,_,f,e,g⟩ := (Ticket.locate h w).resolve_left (clean a)
  exact ⟨r,_,f,e.trans b,g⟩

/-- All arguments, including the auxiliary tape and matrix argument,
remain free. No correctness assumption is made about the pivot. -/
theorem replay_receipt (v : Axis V) (T : MM.Kernels)
    (s : Fin k → Event V K) (Y : Stripe V K) (a : Fin k → Action V K)
    (r : List (Event V K)) (A : Matrix V V K) (size : 4 ≤ v.len) (clean : Start.Bare Y) :
    let p := Reframe.replay v T s Y a r A
    let q := Isolated.replay v T s Y a r A
    let l := (Thaw.labels v (rev r []).val).val
    Fits q p ∧ p.val.2 = A ∧
    ∃ X t, Sweep T.thin v v.len l (copy v A).value X t ∧ Covers v X Y p.val.1 p.time := by
  obtain ⟨w,X,z,t,u,sp,h,e,g⟩ := replay_history v T s Y a r A size
  refine ⟨w,?_,X,t,sp,?_⟩
  · rw [← w.1,e]
  rw [← w.1,e]
  apply covers clean h
  apply le_trans _ w.2
  rw [g]
  omega

variable [DecidableEq K] [Fintype V]

omit [Fintype V] in
theorem high (v : Axis V) (T : MM.Kernels) (s : Fin k → Event V K)
    (p : V → V) (B : Matrix V V K) (D : Finset V) (x : Stripe V K)
    (a : Fin k → Action V K) (r : List (Event V K)) (A : Matrix V V K)
    (size : 4 ≤ v.len) :
    let y := (Ground.Code.prepare v p B D x).val.stripe
    let q := Reframe.replay v T s y a r A
    ∃ X, Covers v X y q.val.1 q.time := by
  obtain ⟨X,_,_,g⟩ := (replay_receipt v T s _ a r A size
    (Start.prepared v p B D x).1).2.2
  exact ⟨X,g⟩

theorem Covers.event {d : Axis V} {X : Matrix V V K} {Y : Stripe V K} {u : Store V K} {c : ℕ}
    (h : Covers d X Y u c) (o : Event V K) (e : o ∈ (unroll d u).val.2) :
    Recorded d X Y c o.low :=
  h _ ((Later.scan d d.len (Unroll.stripe u) [] o e).resolve_right (by simp))

/-- The branch in Harvest.Code.lookup that consults a previously saved
bed can use only a ticket and X, even for a deeply nested node. -/
theorem Covers.fetch {d : Axis V} {X : Matrix V V K} {Y : Stripe V K} {u : Store V K} {c : ℕ}
    (h : Covers d X Y u c)
    (r : Fin ((unroll d u).val.2.length+1)) (i j : V)
    (apart : (unroll d u).val.1.m i ≠ (unroll d u).val.1.m j)
    (within : r.val < (unroll d u).val.2.length) :
    let a := (unroll d u).val
    let s := (Pulse.vector a.2).val
    let o := s ⟨r.val,within⟩
    let p := Harvest.Code.lookup d s a.1 u.B r i j
    ∃ (t : ℕ) (b : Ticket V), Ticket.Issued d Y t b ∧ t+7 ≤ c ∧
      Ticket.decode X b = o.low ∧ p.val = (Ticket.read X b i j).value ∧
      35+(Ticket.read X b i j).events.length ≤ p.time := by
  let a := (unroll d u).val
  let s := (Pulse.vector a.2).val
  let o := s ⟨r.val,within⟩
  have e : o ∈ a.2 := by
    simp only [o,s,vector_val]
    exact List.get_mem _ _
  obtain ⟨t,b,w,l,jb⟩ := h.event o e
  obtain ⟨v,g⟩ := Later.chosen d s a.1 u.B r i j apart within
  obtain ⟨y,f⟩ := Ticket.read_price X b i j
  rw [jb] at y f
  exact ⟨t,b,w,l,jb,v.trans y.symm,(Nat.add_le_add_left f 35).trans_eq g.symm⟩

end
end FastLDMI.Audit.CellOrigin
