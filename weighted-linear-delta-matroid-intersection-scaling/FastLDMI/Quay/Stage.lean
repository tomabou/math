import FastLDMI.Quay.Queue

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


abbrev Record (a n : ℕ) (V K : Type) := Reef.Data (Stop V n) (Seat a) K

def stage (d : Axis V) (n : ℕ) (p : V) (δ : Finset V) (m : V → V)
    (l : List V) (N : List (Block V K)) (o : Many.Extended.Reply V K)
    (C : Board (Fin a) K) (T : List (Fin a × Fin a))
    (s : Stop V n → Wave.Column (Seat a) K) : Pulse (Record a n V K) := do
  let y ← Pulse.read s (.inr p)
  let D ← board C y
  let A ← Pulse.eval (Kernel.lightsCode K (row a)) D
  let r ← pay (openSet d univ δ m N a)
  let S ← reserve r
  let b ← lanes d n o
  let t ← parade n l
  let v ← queue T
  let a₀ ← Pulse.join t v
  let a₁ ← Pulse.join b a₀
  let a₂ ← Pulse.join s a₁
  let a₃ ← Pulse.join S a₂
  let a₄ ← Pulse.join (gap a) a₃
  let a₅ ← Pulse.join (hub a) a₄
  let a₆ ← Pulse.join A a₅
  Pulse.join D a₆

def preset (d : Axis V) (a : ℕ) (B : Matrix V V K) (A : Site V K)
    (p : V) (δ : Finset V) (m : V → V) (l : List V) (N : List (Block V K))
    (o : Many.Extended.Reply V K) (F : TF.Book V K n) :=
  stage d n p δ m l N o (setup a B A (flat N)).result.1 (setup a B A (flat N)).result.2
    (cols a B A (flat N) F)

theorem preset_val (d : Axis V) :
    (preset d a B A p δ m l N o F).val = data d a n A B p δ m l N o F := by
  simp only [preset,stage,Pulse.bind_val,Pulse.read,(board_ok _ _).1,pay_val,
    (reserve_ok _).1,(lanes_ok _ _ _).1,(parade_ok _ _).1,(queue_ok _).1,Pulse.join]
  rfl


end
end FastLDMI.Quay
