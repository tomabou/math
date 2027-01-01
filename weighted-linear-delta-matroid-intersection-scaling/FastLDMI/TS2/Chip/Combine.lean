import FastLDMI.TS2.Chip.Freeze

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress
open Pulse (fill fill_val fill_time cell cell_val cell_time read ref put roll tab
  bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n m l k : ℕ} {L M : List V} {w : V → ℕ} {x y h : V}
    {B : Matrix V V K} {s : Slots V} {f : V → K}
    {d : Axis V} {e : Fin m → V} {R : Finset V}
    {P : Front.Picks V K (m+2)}

variable [Fintype V]

variable {a : Fin n → V} {z : Layout V K n} {β : Matrix V V K}
    {α : MM.Seed} {δ : MM.Bank} {c C N : ℕ}
open Pulse (vector vector_val vector_time)

def finish (δ : MM.Bank) (a : Fin n → V) (H : List V) (e : Fin m → V)
    (A : Matrix V (Fin (m+2)) K) (P : Front.Picks V K (m+2)) := do
  let F ← Front.labels P
  let L ← Buckets.join H F
  let t ← Front.table δ P A a
  freeze e L P t

theorem finish_time (g : δ.Good) (a : Fin n → V) (H : List V) (e : Fin m → V)
    (A : Matrix V (Fin (m+2)) K) (P : Front.Picks V K (m+2)) :
    (finish δ a H e A P).time ≤ 39+37*P.length+19*H.length+
      Front.expense δ K n (m+2) P.length := by
  have x := Front.labels_time P
  have y := Buckets.join_time H (P.map Prod.fst)
  have z := Front.table_time g P A a
  have t := freeze_time e (H ++ P.map Prod.fst) P (Front.table δ P A a).val
  rw [List.length_append,List.length_map] at t
  simp only [finish,bind_time,Front.labels_val,Buckets.join_val]
  omega

theorem finish_val {H : List V} (u : s.Total B f) (p : s.hub h = h) (v : Dense s h e)
    (b : H = (List.finRange m).map e) (g : Good s h e B f w x P) (a : Fin n → V)
    (o : δ.Good) :
    Fits s h B f w a (finish δ a H e (signature s h e B f x) P).val
      (Front.keys P) (Front.coeff P (signature s h e B f x)) := by
  simp only [finish,bind_val,b,Front.labels_val,Buckets.join_val]
  exact stamp u p v g a (Front.table_val o g _)

def combine (d : Axis V) (α : MM.Seed) (δ : MM.Bank) (a : Fin n → V)
    (s : Slots V) (h x : V) (get : Read V K) (f : V → K) (w : V → ℕ) (H : List V) := do
  let e ← vector H
  let X ← select d α s h x get f w e
  let A ← Pulse.fst X
  let P ← Pulse.snd X
  finish δ a H e A P

end Chip

end
end FastLDMI.TS2
