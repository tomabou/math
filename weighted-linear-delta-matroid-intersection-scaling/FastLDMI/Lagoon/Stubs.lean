import FastLDMI.Lagoon.Ask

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


def stub (d : Axis V) (p : V) (L : List (TF.Entry V K)) (o : Many.Extended.Reply V K)
    (π : V → U) (g : U → Bool) (u : Event a n V K) : Pulse (Stub U V) := do
  let j ← Cay.Code.slot π g u
  let y ← Pulse.ref (draw d p L o u)
  Pulse.join j y

def stubs (d : Axis V) (p : V) (L : List (TF.Entry V K)) (o : Many.Extended.Reply V K)
    (π : V → U) (g : U → Bool) (E : List (Event a n V K)) :=
  Pulse.roll E (stub d p L o π g) [] Pulse.cons

theorem stubs_le (d : Axis V) (p : V) (L : List (TF.Entry V K)) (o : Many.Extended.Reply V K)
    (π : V → U) (g : U → Bool) (E : List (Event a n V K)) :
    (stubs d p L o π g E).time ≤ 3+38*E.length := by
  refine (Pulse.roll_le (n:=27) (m:=5) E (p:=stub d p L o π g) [] Pulse.cons ?_
    (fun _ _ => le_rfl)).trans (by omega)
  intro v
  simp only [stub,Pulse.bind_time,Pulse.ref_time,Pulse.join]
  have := Cay.Code.slot_le (g:=v) (π:=π) (h:=g)
  omega

include z

theorem stubs_ok (k₀ p₀ : U) (ι : U → V) (π : V → U) (e : E ⊆ page true B A N p W) :
    List.Forall₂ (Crag.Match (Cove.rate k c*(r.length+1)*(d.len+1)))
      (E.map (ink ι π k₀ p₀ p v F j₀ u₀ W)) (stubs d p (flat N) o π (marked π k₀ p₀ W) E).val := by
  induction E with
  | nil => exact .nil
  | cons u R ih =>
    rw [stubs,Pulse.roll,List.map_cons]
    refine List.Forall₂.cons ?_ (ih (fun _ m => e (.tail _ m)))
    refine ⟨?_,Cove.lookup (z:=z) (e (.head _))⟩
    simp only [stub,Pulse.bind_val,Cay.Code.slot_val,Pulse.join]
    rfl


end
end FastLDMI.Lagoon
