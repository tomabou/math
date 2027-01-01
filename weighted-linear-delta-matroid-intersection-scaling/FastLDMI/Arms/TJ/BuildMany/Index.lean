import FastLDMI.Arms.TJ.Gather.Packed

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace BuildMany

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s D : Finset V} {r : V → K} {j k : V}
    {C : V → V → K} {l : List V}
    {n c b f q : ℕ} {v : Fin n → V → K} {z : Fin n → Finset V}
    {L : List (Band (Fin n) V K)} {N : List (Loom.Block V K)}
    {J : V → Board (Fin n) K} {T : List (Fin n × Fin n)}
    {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : Fin n → Fin n → K} {S : Finset (Lane.Idx A (Fin n))}
    {a₀ : A} {a : Finset (Fin n)} {axis : Axis A}
    {W : List (Label (Lane.Idx A (Fin n)) K)}
    {o : Order (Lane.Idx A (Fin n))} {mask : ℕ → Bool}
    {F G : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Lane Loom Queue

variable {x : V} {P : List (Site V K)} {y : Many.Extended.Reply V K} {k u : ℕ}
open Gather

def pin (x : V) (l : List V) : Start (x::l) := OrderDual.toDual (Fin.last l.length)

theorem pin_min (i : Start (x::l)) : pin x l ≤ i :=
  Fin.le_last (OrderDual.ofDual i)

def axisOf (l : List V) : Axis (Start l) := Axis.fin l.length ⟨1,0,0,0⟩

def index (l : List V) (n : ℕ) (i : Idx (Start l) (Fin n)) : ℕ :=
  Sum.elim (fun a => l.length-1-(OrderDual.ofDual a).val)
    (fun j => l.length+j.val) (ofLex i)

theorem index_inc (l : List V) (n : ℕ) : StrictMono (index l n) := by
  intro a b
  induction a using Lane.cases with
  | u a =>
    induction b using Lane.cases with
    | u b =>
      intro w
      have e := src_lt.mp w
      change (OrderDual.ofDual b).val < (OrderDual.ofDual a).val at e
      change l.length-1-(OrderDual.ofDual a).val < l.length-1-(OrderDual.ofDual b).val
      omega
    | v i =>
      intro
      change l.length-1-(OrderDual.ofDual a).val < l.length+i.val
      omega
  | v i =>
    induction b using Lane.cases with
    | u b => exact fun y => (y.asymm src_first).elim
    | v j =>
      intro w
      exact Nat.add_lt_add_left (show i < j from pos_lt.mp w) _

def order (l : List V) (n : ℕ) : Order (Idx (Start l) (Fin n)) :=
  ⟨Axis.sum (axisOf l) (Axis.fin n ⟨1,0,0,0⟩),index l n,index_inc l n⟩

theorem card_start (l : List V) : Fintype.card (Start l) = l.length :=
  Fintype.card_fin l.length

end BuildMany

end
end FastLDMI.Arms.TJ
