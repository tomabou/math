import FastLDMI.Lagoon.Bill
import FastLDMI.Crag.Provided

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Lagoon
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin
open Global.Finder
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

variable {U : Type} [Fintype U] [DecidableEq U] {ι : U → V} {π : V → U}
    {price : U → ℤ} {S : Slots U} {i₀ j₁ k₀ p₀ : U} {x₀ y₀ : U → K}
    {c₀ : ℕ → ℤ} {D : List (Jet.Rod U K)} {w₀ : Axis U}

variable {g₀ : Place S price ι π δ l Q} {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}
    {e₀ : ∀ j, Fen.colored price (c₀ j) (Fen.roots ι (Basin.place p v) j)}
    {E : List (Event a n V K)}

open Crag Reef
variable {P₁ R₁ : List (Event a n V K)} {v₁ : Event a n V K}
    {k₁ : Ink U V K} {T₁ : List (Ink U V K)}

variable {pos : page true B A N p W = P₁ ++ u :: R₁}
    {mark : Cay.name π k₀ p₀ W.1 u = some i₀}


def compute (w₀ : Axis U) (d : Axis V) (π : V → U) (k₀ p₀ : U)
    (k : ℕ) (w : Many.Extended.Solver V K) (e : w.Deterministic) (h q : V → V)
    (B : Matrix V V K) (A : Site V K) (p : V) (H δ : Finset V) (m : V → V)
    (l r : List V) := do
  let X ← Quay.assemble d k w e h q B A p H δ m l r
  install w₀ d π k₀ p₀ p X

def rate (k c : ℕ) := Quay.price k c + Cove.rate k c + 12000

include g₀ a₀ b₀

theorem provided (w₀ : Axis U) (d : Axis V) (k₀ p₀ : U) {w : Many.Extended.Solver V K}
    (e : Many.Extended.Serves w k c) (x : Dune.Input h q B A p H δ m l r k) :
    Provided (frame S price k₀ p₀ ι π δ m h B H l) A
      (compute w₀ d π k₀ p₀ k w e.det h q B A p H δ m l r)
      (rate k c) (d.len+1) (r.length+1) (d.len+1) := by
  obtain ⟨i,y⟩ := Quay.assemble_ok d k e x
  simp only [Provided,compute,Pulse.bind_val,Pulse.bind_time]
  generalize j : (Quay.assemble d k w e.det h q B A p H δ m l r).val = X at *
  cases i with
  | @case N t o n F j₀ a v u₀ M W z =>
    have a₁ := installed (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) w₀ k₀ p₀
    have a₂ := bill (z:=z) (g₀:=g₀) w₀ k₀ p₀
    refine ⟨_,a₁.mono (show Cove.rate k c ≤ rate k c by unfold rate;omega)
      le_rfl le_rfl le_rfl,?_⟩
    refine (Nat.add_le_add (Nat.add_le_add_right y _) a₂).trans ?_
    simp only [data,rate]
    ring_nf;omega


end
end FastLDMI.Lagoon
