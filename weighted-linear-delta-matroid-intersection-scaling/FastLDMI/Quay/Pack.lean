import FastLDMI.Quay.Layout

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


def pack (d : Axis V) (a n : ℕ) (A : Site V K) (B : Matrix V V K)
    (p : V) (δ : Finset V) (m : V → V) (l : List V)
    (N : List (Block V K)) (o : Many.Extended.Reply V K) (U : List (TF.Entry V K)) := do
  let t ← table d a n A B U o
  let G ← pay (setup a B A U)
  let C ← Pulse.fst G
  let T ← Pulse.snd G
  stage d n p δ m l N o C T t

include w
theorem pack_ok (d : Axis V) :
    let x := pack d a n A B p δ m l N o (flat N)
    x.val = data d a n A B p δ m l N o F ∧
    x.time ≤ (2*c+Tree.port k+7000)*(r.length+1)*(d.len+1) := by
  have y := table_ok (w:=w) d
  simp only [pack,Pulse.bind_val,Pulse.bind_time,pay_val,pay_time,Pulse.fst,Pulse.snd,y.1]
  refine ⟨preset_val d,?_⟩
  have z := preset_le (w:=w) d
  unfold preset at z
  have x := w.count
  have e := (Spoke.sizes w.fielding.row d).2.2
  rw [List.length_cons] at e
  have f : (a+1)^2 ≤ (r.length+1)*(d.len+1) := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have f₁ := (w.links.setup_bound (A:=A)).trans (Nat.mul_le_mul_left _ f)
  have u := y.2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (show a+1 ≤ r.length+1 by omega)) (show a+n+d.len+1 ≤ 2*(d.len+1) by omega))
  ring_nf at z f₁ u ⊢;omega


end
end FastLDMI.Quay
