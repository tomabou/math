import FastLDMI.Quay.Pack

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


abbrev Sheets (a n : ℕ) (V K : Type) := Heap a n V K × List (Event a n V K) ×
  List (Event a n V K)

def bindery (X : Record a n V K) : Pulse (Sheets a n V K) := do
  let W ← Reef.compile (standardOrder (a+2)) X
  let C ← Pulse.fst X
  let L ← Pulse.fst W
  let D ← Pulse.snd W
  let g ← Reef.showAll false C L D
  let h ← Reef.showAll true C L D
  let b ← Pulse.join g h
  Pulse.join W b

def print (d : Axis V) (a n : ℕ) (A : Site V K) (B : Matrix V V K)
    (p : V) (δ : Finset V) (m : V → V) (l : List V)
    (N : List (Block V K)) (o : Many.Extended.Reply V K) (U : List (TF.Entry V K)) :=
  pack d a n A B p δ m l N o U >>= bindery

def sheets (B : Matrix V V K) (A : Site V K) (N : List (Block V K)) (p : V)
    (W : Heap a n V K) : Sheets a n V K :=
  (W,page false B A N p W,page true B A N p W)

include w
theorem bound (d : Axis V) :
    let X := data d a n A B p δ m l N o F
    let Y := bindery X
    let W := (Reef.compile (standardOrder (a+2)) X).val
    Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W ∧
    Y.val = sheets B A N p W ∧
    Y.time ≤ 1100000000*(r.length+1)*(d.len+1) := by
  let X := data d a n A B p δ m l N o F
  let Y := Reef.compile (standardOrder (a+2)) X
  obtain ⟨s,g⟩ := w.compile d (standardOrder (a+2))
  have f (b : Bool) : (Reef.showAll b X.1 Y.val.1 Y.val.2).time ≤
      4200*(d.len+1) := by
    refine (s.path.show_cost b).trans ?_
    rw [Fintype.card_fin]
    have := s.dim
    omega
  refine ⟨s,?_⟩
  simp only [bindery,Pulse.bind_val,Pulse.bind_time,Pulse.fst,Pulse.snd,Pulse.join,
    (Reef.showAll_ok _ _ _ _).1]
  refine ⟨rfl,?_⟩
  have x := f true;have y := f false
  unfold Y X at x y
  ring_nf at g ⊢;omega


end
end FastLDMI.Quay
