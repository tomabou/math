import FastLDMI.Quay.Details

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


variable {Z : Fin a → TF.Cell V}

def tap (Z : Fin a → TF.Cell V) (G : Fin a → Stop V n → K)
    (e : Stop V n) (i : Fin a) := do
  let x ← Pulse.read Z i
  let k ← Pulse.ref x.base
  let b ← Pulse.lt k i.val
  Pulse.test b (fun _ => do
    let r ← Pulse.read G i
    Pulse.read r e) (fun _ => Pulse.ref 0)

def tipOf (Z : Fin a → TF.Cell V) (G : Fin a → Stop V n → K) (h : Stop V n → K)
    (e : Stop V n) : Pulse (Wave.Column (Seat a) K) := do
  let x ← Pulse.read h e
  let u ← Pulse.tab (fin a) (tap Z G e)
  let r ← longer u 0 0
  let y ← Pulse.join x r
  Pulse.ref ⟨y.1,y.2⟩

def bank (d : Axis V) (Z : Fin a → TF.Cell V) (G : Fin a → Stop V n → K) (h : Stop V n → K) :=
  Pulse.tab (axis d n) (tipOf Z G h)

omit [DecidableEq K] [Fintype V] [DecidableEq V] in
theorem tip_le (e : Stop V n) (Z : Fin a → TF.Cell V) (G : Fin a → Stop V n → K)
    (h : Stop V n → K) : (tipOf Z G h e).time ≤ 120*(a+1) := by
  have t := Pulse.tab_le (fin a) (p:=tap Z G e) (n:=20) fun i => by
    simp only [tap,Pulse.bind_time,Pulse.read,Pulse.ref_time,Pulse.lt,Pulse.test_time]
    split <;> decide
  rw [Axis.length_eq,Fintype.card_fin] at t
  have l := (longer_ok (Pulse.tab (fin a) (tap Z G e)).val 0 0).2
  simp only [tipOf,Pulse.bind_time,Pulse.bind_val,Pulse.read,Pulse.join,Pulse.ref_time]
  omega

omit [DecidableEq K] in
theorem tip_eq (Z : Fin a → TF.Cell V) (B : Matrix V V K) (F : TF.Book V K n)
    (f : V → K) (e : Stop V n) :
    (tipOf Z (wire B F Z) (Atoll.fresh F f) e).val = tip B f Z (Stop.col F e) := by
  have y : (Pulse.tab (fin a) (tap Z (wire B F Z) e)).val = body B Z (Stop.col F e) := by
    funext i
    simp only [Pulse.tab_val,tap,Pulse.bind_val,Pulse.read,Pulse.ref_val,
      Pulse.test_val,Pulse.lt,decide_eq_true_eq,body,wire,Atoll.fresh]
  simp only [tipOf,Pulse.bind_val,y,(longer_ok _ _ _).1,Pulse.join,Pulse.read,Pulse.ref_val]
  rfl

omit [DecidableEq K] [DecidableEq V] in
theorem bank_le (d : Axis V) (Z : Fin a → TF.Cell V) (G : Fin a → Stop V n → K)
    (h : Stop V n → K) : (bank d Z G h).time ≤ 130*(a+1)*(n+d.len+1) := by
  refine (Pulse.tab_le _ (fun i => tip_le i Z G h)).trans ?_
  rw [axis_size];ring_nf;omega


end
end FastLDMI.Quay
