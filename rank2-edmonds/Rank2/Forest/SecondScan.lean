import Rank2.Forest.Sight
import Rank2.Forest.TotalTest

/-! Searching a two-row panel and converting a discrepancy to
a persistent record in one invocation of the forest advice. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Archive
open Internal Circuit PairScan

variable {m p w h d t : ℕ} {K I : Type} [Field K] [DecidableEq K] [Fintype I]
    {O : Memory m p} {C : Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} {e : I → Line m}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A O}
    {z : Bank A (Line m) I}

def visit (s : Sight A O) (e : I → Line m)
    (z : Bank A (Line m) I) (i : Fin m) : Select A (Option (Ticket O)) :=
  (examineGrid Fin.val (columnKey ∘ e) (fun j : Fin 2 × I => z (i,j.1) j.2)).bind fun
    | none => .label none
    | some j =>
      (s.atRow (i,j.1) (e j.2)).bind fun n => .label (some (j.1,n))

def Observed (O : Memory m p) (C : Mid m K) (R : EntryTable m p K)
    (v : Probe p K) (e : I → Line m) (i : Fin m) :
    Option (Ticket O) → Prop
  | none => ∀ j k, (C*O.forest.Q C (R*v)) (i,j) (e k) = 0
  | some j => Saved (Space.atRow C (i,j.1)) C (R*v) R j.2.2

def secondPrice (m w d k : ℕ) := 2*k*(d+4) + Sight.work m w

theorem visited (hs : s.Ready g x C R v u w h)
    (hz : Delivers g z x ((C*O.forest.Q C (R*v)).submatrix id e) d t)
    (i : Fin m) :
    Selects g (visit s e z i) x (Observed O C R v e i)
      (secondPrice m w d (Fintype.card I)) (max t (Sight.peak h)) := by
  have hp := examined_grid Fin.val (columnKey ∘ e) (c := fun j : Fin 2 × I => z (i,j.1) j.2)
    (f := fun j => (C*O.forest.Q C (R*v)) (i,j.1) (e j.2))
    (fun j => hz (i,j.1) j.2)
  rw [Fintype.card_prod,Fintype.card_fin] at hp
  unfold visit secondPrice
  refine hp.bind ?_
  rintro (_|j) hj
  · exact Selects.label (fun r b => hj (r,b))
  · exact (hs.at_entry (i := (i,j.1)) (j := e j.2) hj).map
      (fun n hn => hn.2)

def gather (s : Sight A O) (z : Bank A (Line m) (Line m)) :
    Select A (Fin m → Option (Ticket O)) :=
  Flow.assured (visit s id z)

theorem gathered {z : Bank A (Line m) (Line m)} (hs : s.Ready g x C R v u w h)
    (hz : Delivers g z x (C*O.forest.Q C (R*v)) d t) :
    Selects g (gather s z) x (fun f => ∀ i, Observed O C R v id i (f i))
      (m*secondPrice m w d (m*2)) (max t (Sight.peak h)) := by
  have hp := Selects.assured (F := visit s id z) (U := Observed O C R v id)
    (v := fun _ => secondPrice m w d (Fintype.card (Line m)))
    (visited hs (e := id) (d := d) (t := t) hz)
  unfold Line at hp
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hp
  exact hp

end Rank2.Forest.Archive
