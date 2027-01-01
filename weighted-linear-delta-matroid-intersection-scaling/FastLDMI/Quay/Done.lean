import FastLDMI.Quay.Launch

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


def assemble (d : Axis V) (k : ℕ) (w : Many.Extended.Solver V K) (e : w.Deterministic)
    (h q : V → V) (B : Matrix V V K) (A : Site V K) (p : V)
    (H δ : Finset V) (m : V → V) (l r : List V) := do
  let x ← Dune.plant d k w e (l,r,h,q,B,A,p,H,δ,m)
  let N ← Pulse.fst x
  let t ← Pulse.snd x
  let o ← Pulse.snd t
  printAll d A B p δ m l N o

def price (k c : ℕ) := Dune.bill k c + budget k c + 150

inductive Built (d : Axis V) (h q : V → V) (B : Matrix V V K) (A : Site V K)
    (p : V) (H δ : Finset V) (m : V → V) (l r : List V) (k c : ℕ) :
    Atlas V K → Prop
  | case {N t o n F j₀ a v u₀ M W} :
    Suite (n:=n) (a:=a) d h q B A p H δ m l r k c N t o F j₀ v u₀ M W →
    Built d h q B A p H δ m l r k c (full B A p N o W)

theorem assemble_ok (d : Axis V) (k : ℕ) {w : Many.Extended.Solver V K}
    (e : Many.Extended.Serves w k c) (x : Dune.Input h q B A p H δ m l r k) :
    let y := assemble d k w e.det h q B A p H δ m l r
    Built d h q B A p H δ m l r k c y.val ∧ y.time ≤ price k c * (r.length+1)*(d.len+1) := by
  obtain ⟨⟨n,F,j₀,y⟩,j⟩ := Dune.plant_ok d k e x
  obtain ⟨v,u₀,M,b⟩ := Basin.fit y rfl
  obtain ⟨⟨W,s,u⟩,z⟩ := printAll_ok (w:=b) d
  simp only [assemble,Pulse.bind_val,Pulse.bind_time,Pulse.fst,Pulse.snd,u]
  refine ⟨.case s,?_⟩
  unfold price
  rw [mul_right_comm _ (d.len+1)] at j
  ring_nf at j z ⊢;omega


end
end FastLDMI.Quay
