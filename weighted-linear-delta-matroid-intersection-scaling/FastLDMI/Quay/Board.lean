import FastLDMI.Quay.Table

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


def widen (R : Fin a → Fin a → K) (i : Fin a) := do
  let r ← Pulse.read R i
  longer r 0 0

def board (C : Board (Fin a) K) (x : Wave.Column (Seat a) K) := do
  let h ← Pulse.fst C
  let t ← Pulse.ref x.head
  let u ← longer h t 0
  let r ← Pulse.snd C
  let g ← Pulse.tab (fin a) (widen r)
  let b ← Pulse.ref x.row
  let z ← Pulse.tab (row a) (fun _ => Pulse.ref (0 : K))
  let k ← longer g b z
  Pulse.join u k

omit [DecidableEq K]
theorem wide_ok (R : Fin a → Fin a → K) :
    (Pulse.tab (fin a) (widen R)).val = (fun j => Basin.lift (R j) 0 0) ∧
    (Pulse.tab (fin a) (widen R)).time ≤ 80*(a+1)^2 := by
  constructor
  · funext i;exact (longer_ok _ _ _).1
  refine (Pulse.tab_le _ (n:=4+60*(a+1)) (fun i => ?_)).trans ?_
  · simp only [widen,Pulse.bind_time,Pulse.read,Pulse.bind_val]
    exact Nat.add_le_add_left (longer_ok _ _ _).2 _
  rw [Axis.length_eq,Fintype.card_fin];ring_nf;omega

theorem board_ok (C : Board (Fin a) K) (x : Wave.Column (Seat a) K) :
    (board C x).val = Basin.base C x ∧ (board C x).time ≤ 250*(a+1)^2 := by
  have h := longer_ok C.1 x.head 0
  have j := wide_ok C.2
  have z := Pulse.tab_le (row a) (p:=fun _ => Pulse.ref (0:K)) (n:=1) (fun _ => le_rfl)
  have m : (Pulse.tab (row a) fun _ => Pulse.ref (0:K)).val = (0:Seat a → K) := rfl
  rw [Axis.length_eq,Fintype.card_fin] at z
  have y := longer_ok (fun j => Basin.lift (C.2 j) 0 0) x.row (0:Seat a → K)
  simp only [board,Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Pulse.ref_val,
    Pulse.join,Pulse.fst,Pulse.snd,h.1,j.1,m,y.1]
  exact ⟨rfl,by have := h.2;have := j.2;have := y.2;ring_nf at *;omega⟩


end
end FastLDMI.Quay
