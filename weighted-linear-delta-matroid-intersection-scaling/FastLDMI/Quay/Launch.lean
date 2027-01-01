import FastLDMI.Quay.Atlas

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


structure Atlas (V K : Type) where
  U : List (TF.Entry V K)
  o : Many.Extended.Reply V K
  a : ℕ
  n : ℕ
  Z : Sheets a n V K

def printAll (d : Axis V) (A : Site V K) (B : Matrix V V K)
    (p : V) (δ : Finset V) (m : V → V) (l : List V)
    (N : List (Block V K)) (o : Many.Extended.Reply V K) : Pulse (Atlas V K) := do
  let t ← spread N
  let U ← Pulse.fst t
  let a ← Pulse.snd t
  let n ← Pulse.ref o.width
  let Z ← print d a n A B p δ m l N o U
  let x ← Pulse.join U o
  let y ← Pulse.join a n
  let _ ← Pulse.join y Z
  Pulse.ref ⟨x.1,x.2,a,n,Z⟩

def full (B : Matrix V V K) (A : Site V K) (p : V) (N : List (Block V K))
    (o : Many.Extended.Reply V K) (W : Heap a n V K) : Atlas V K :=
  ⟨flat N,o,a,n,sheets B A N p W⟩

include w
theorem printAll_ok (d : Axis V) :
    let y := printAll d A B p δ m l N o
    (∃ W, Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W ∧
      y.val = full B A p N o W) ∧
    y.time ≤ (budget k c+100)*(r.length+1)*(d.len+1) := by
  obtain ⟨⟨W,b,y⟩,u⟩ := print_ok (w:=w) d
  have x := spread_ok N
  rw [←w.volume] at x
  have m₁ : o.width = n := w.good.size
  simp only [printAll,Pulse.bind_val,Pulse.bind_time,x.1,Pulse.fst,Pulse.snd,
    Pulse.ref_val,Pulse.ref_time,m₁,y,Pulse.join]
  have := w.count
  exact ⟨⟨W,b,rfl⟩,by have := x.2;ring_nf at u ⊢;omega⟩


end
end FastLDMI.Quay
