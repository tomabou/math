import FastLDMI.Cove.Strip

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Cove
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin Quay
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

variable {S : Finset (Seat a)} {E : List (Slot V K)}


def unpack (d : Axis V) (p : V) (U : List (TF.Entry V K)) (o : Many.Extended.Reply V K)
    (u : Event a n V K) := do
  let z ← Reef.recover (standardOrder (a+2)) u
  let s ← strip d U u z
  let e ← Pulse.ref u.key
  let t ← more d p o e
  merge d s t

def rate (k c : ℕ) := Tree.port k+c+200000000

omit [Fintype V] [Field K] [DecidableEq K] in
theorem union (p : V) (u₀ : Fin a → Finset V) (F : TF.Book V K n) (j₀ : Fin n → V)
    (u : Event a n V K) (S : Finset (Seat a)) :
    gather (pad u₀) (need u S) ∪ part p F j₀ u.key = Atoll.decoded p F j₀ (pad u₀) u S := by
  rw [Atoll.decoded,need]
  cases u.key with
  | none => simp [gather_insert,part,decode,union_comm]
  | some => rfl

include z

theorem unpack_ok (b : Reef.First (sig p v F g) u (page false B A N p W)) :
    (unpack d p (flat N) o u).val = Basin.read p F j₀ u₀ (standardOrder (a+2)) u ∧
    (unpack d p (flat N) o u).time ≤ rate k c * (r.length+1)*(d.len+1) := by
  let O := standardOrder (a+2)
  obtain ⟨_,v₁⟩ := path (z:=z) b O
  have y := (z.relay.replay b O).2
  rw [Fintype.card_fin] at y
  have j := strip_ok (w:=z.toFit) d v₁
  have t := more_ok (w:=z.toFit) d u.key
  have m := merge_ok d (gather (pad u₀) (need u (Reef.recover O u).val)) (part p F j₀ u.key)
  unfold O at j y m
  simp only [unpack,Pulse.bind_val,Pulse.bind_time,Pulse.ref_time,Pulse.ref_val,j.1,t.1,m.1,union]
  refine ⟨rfl,?_⟩
  have e := z.count
  have f := z.dim
  have g : (a+1)^2 ≤ (r.length+1)*(d.len+1) := by
    rw [sq];exact Nat.mul_le_mul (by omega) (by omega)
  have b₁ := Nat.mul_le_mul_left (Tree.port k) g
  have b₂ := Nat.mul_le_mul (Nat.mul_le_mul_left c (show n+1 ≤ r.length+1 by omega))
    (show n+1+l.length ≤ d.len+1 by omega)
  have x := j.2;have q := t.2;have m₁ := m.2
  unfold rate
  unfold Many.bill at q
  ring_nf at x y m₁ q b₁ b₂ g ⊢;omega


end
end FastLDMI.Cove
