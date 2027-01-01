import FastLDMI.Window.Tiles.Line

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Tiles
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

open Recode Cells
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {v : Axis V} {k n N κ d r : ℕ} {e : Fin k → V} {g : V → Fin k}
  {b : Axis (Fin k)} {a : V ≃ Fin n} {C D : Finset V} {i j : V}
  {P : Arbor.Input V K} {x y z : Store V K}
  {B L : Matrix V V K} {A : Matrix (Fin k) (Fin k) K}
  {c : Session.Capsule (Fin k) K}

variable {h : 0 < k} {M : Buffer k K} {f : V → K} {l : List (Fin k)}

variable {Y : Matrix V V K}

theorem row_le (i : V) :
    (row v b a h M e g C B Y i).cost ≤ 14+25*k+(if i ∈ C then 35*v.len else 0) := by
  rw [row]
  split
  · have t := tab_le v (f:=high a h M g C Y i) (n:=30) (fun _ => le_rfl)
    change (tab v (high a h M g C Y i)).cost+10 ≤ _
    omega
  change (write a h M e i (B i) b.indices).cost+10 ≤ _
  rw [write_cost]
  have t : b.indices.length = k := b.length_eq.trans (Fintype.card_fin k)
  omega

theorem merge_cost (p : k = C.card) :
    (merge v b a h M e g C B Y).cost ≤ 4+60*v.len*(k+1) := by
  have t := sum_le_sum (s:=univ) (fun i _ => row_le (b:=b) (v:=v) (a:=a) (h:=h)
    (M:=M) (e:=e) (g:=g) (B:=B) (Y:=Y) (C:=C) i)
  simp only [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,card_univ,←v.length_eq,←p,Nat.cast_id] at t
  unfold merge
  rw [tab_cost]
  ring_nf at t ⊢
  omega

theorem div_chunk (p : 0 < k) (w : k+1 ≤ n) :
    (n/k+1)*(k+1) ≤ 3*n := by
  have l := Nat.div_mul_le_self n k
  have t := Nat.div_le_self n k
  nlinarith

theorem square_charge (p : 0 < k) (w : k+1 ≤ N) (x : n+1 ≤ N) :
    (n/k+1)*(41*(k+1)^2+κ+30) ≤ (n/k+1)*κ + 213*N*(k+1) := by
  have lo := div_chunk p w
  have t := Nat.mul_le_mul_right (k+1) lo
  have u := Nat.div_le_self N k
  refine le_trans (b:=(n/k+1)*κ+(N/k+1)*(41*(k+1)^2+30)) ?_ ?_
  · rw [add_comm (41*(k+1)^2),add_assoc, mul_add]
    gcongr
    · omega
  ring_nf at t lo ⊢
  omega

end Tiles

end
end FastLDMI.Gliding
