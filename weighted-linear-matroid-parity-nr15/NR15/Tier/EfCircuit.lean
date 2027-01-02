import NR15.Tier.EcFund
import NR15.Tier.EeLeaf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Pins
variable {w : Directory F J} {i : J} {V : Type} [Fintype V] [DecidableEq V]


def active (w : Directory F J) (e : 2 < s) : Stem F (Book F) J (Terminal F) where
  region := w.zone
  arg := w.raw
  terminal := Subtype.val
  heavy i := heavy (w.arg i)
  data i := shortData (w.arg i)
  price i k := Mid.price s (w.zone i) (w.ref i k)
  nn _ _ := price_nn e _ _

def spec (w : Directory F J) : J ⊕ Terminal F → Return F → Prop :=
  Sum.elim w.claim (fun k y => y = tip k.val)

def ledger (w : Directory F J) (s : ℝ) : Upper.Accounts F J (Terminal F) where
  rows i := lanes (w.zone i).a (w.zone i).c (w.zone i).d (w.zone i).N
  width i := 64*(w.zone i).N
  prepaid _ := 0
  degree i := (shortPage (w.arg i)).n true - 1
  base := Sum.elim (fun i => balance s (w.zone i)) (fun k => (count k.val:ℝ)+1)
  tip k := tip k.val

def Coupled (w : Directory F J) (i : J) (c : Channels F IDs V (size (w.arg i)))
    (tip : V → Fin (size (w.arg i))) :=
  ∀ k z, test c k z →
    let a := pass (w.arg i) (c.pin k).val z
    match w.ref i (tip k).val with
    | none => branch a = false ∧ returned c k z (Double.tip a)
    | some y => ∃ j, w.raw j = a ∧ w.zone j = (w.zone i).atNode y ∧
        ∀ u, w.claim j u → returned c k z u

structure Circuit (w : Directory F J) (i : J) where
  V : Type
  [v : Fintype V]
  [d : DecidableEq V]
  c : Channels F IDs V (size (w.arg i))
  tip : V → Fin (size (w.arg i))
  job : Pins.Job (shortPage (w.arg i)) c tip (heavy (w.arg i)).data
    (count (w.arg i)) (pivot (w.arg i)) (w.claim i)
  actual : Groups.Distributes (shortPage (w.arg i)) c tip (heavy (w.arg i)).data
    (count (w.arg i)) ((shortPage (w.arg i)).n true - 1)
  links : Coupled w i c tip

attribute [instance] Circuit.v Circuit.d

namespace Circuit
variable (n : Circuit w i)

theorem asks (e : 2 < s) (k : n.V) (z : Mem F) :
    (active w e).ask i (n.tip k).val z = pass (w.arg i) (n.c.pin k).val z := by
  refine Prod.ext ?_ rfl
  change (shortData (w.arg i)).2.2.1 ((shortPage (w.arg i)).owner (n.tip k).val) = _
  rw [n.job.owner]
  exact child_at (a:=w.arg i) (r:=NR15.Strip.fast (heavy (w.arg i))) (n.c.pin k).isLt

def descent (n : Circuit w i) (e : 2 < s) (h : Budgeted (w.arg i) (w.zone i) (w.ref i)) :
    Upper.Layer (active w e) (ledger w s) (spec w) i where
  V := n.V
  c := n.c
  tip := n.tip
  job := n.job
  actual := n.actual
  step := by
    intro k z u
    have l := n.links k z u
    have q := n.asks e k z
    let a := pass (w.arg i) (n.c.pin k).val z
    dsimp only at l
    cases m : w.ref i (n.tip k).val with
    | none =>
      rw [m] at l
      refine ⟨.inr ⟨a,l.1⟩,q.symm,gate_pos _ _ _,Nat.zero_le _,?_,rfl,?_⟩
      · change (count (w.arg i):ℝ)+1 ≤ Mid.price s (w.zone i) (w.ref i (n.tip k).val)
        rw [m,price_tip]
        exact add_le_add_left (Nat.cast_le.mpr h.labels) _
      intro y p
      have t : y = Double.tip a := p
      exact t.symm ▸ l.2
    | some y =>
      rw [m] at l
      obtain ⟨j,d,r,g⟩ := l
      refine ⟨.inl j,d.trans q.symm,?_,?_,?_,?_,g⟩
      · change (w.zone j).level < (w.zone i).mid
        rw [r]
        exact (w.zone i).descend (h.links.parent _ _ m)
      · change 64*(w.zone j).N ≤ 64*(w.zone i).N
        rw [r]
        exact le_rfl
      · change balance s (w.zone j) ≤ Mid.price s (w.zone i) (w.ref i (n.tip k).val)
        rw [r,m]
        exact price_cover _ _ _
      have q := congrArg count d
      exact q
end Circuit

end NR53.Recovery.Book.Double

