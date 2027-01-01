import FastLDMI.Quay.Stage

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Quay
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}

variable {Q : V → ℤ} {e : Stop V n}

variable {W : Heap a n V K} {u : Event a n V K}
    {z : Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W}


include w
theorem stage_le (d : Axis V) (C : Board (Fin a) K) (T : List (Fin a × Fin a))
    (x : T.length ≤ a+2) (s : Stop V n → Wave.Column (Seat a) K) :
    (stage d n p δ m l N o C T s).time ≤ 6000*(a+1)^2+50*(l.length+n+d.len+1) := by
  have b := (board_ok C (s (.inr p))).2
  have z := Pulse.eval_le (Kernel.lightsCode K (row a)) (board C (s (.inr p))).val
  conv_rhs at z => rw [Axis.length_eq,Fintype.card_fin]
  have j := w.links.open_time (d:=d)
  have v := (reserve_ok (openSet d univ δ m N a).result).2
  have u := (lanes_ok d n o).2
  have f := (parade_ok n l).2
  have q := (queue_ok T).2
  simp only [stage,Pulse.bind_time,Pulse.bind_val,Pulse.read,pay_val,pay_time,Pulse.join]
  ring_nf at b z j ⊢;omega

theorem preset_le (d : Axis V) :
    (preset d a B A p δ m l N o F).time ≤ 6100*(r.length+1)*(d.len+1) := by
  have t := w.tags.small
  rw [List.length_map,Fintype.card_fin] at t
  refine (stage_le (w:=w) d _ _ t _).trans ?_
  have x := w.count
  have y := (Spoke.sizes w.fielding.row d).2.2
  rw [List.length_cons] at y
  have f : (a+1)^2 ≤ (r.length+1)*(d.len+1) := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  ring_nf at f ⊢;omega


end
end FastLDMI.Quay
