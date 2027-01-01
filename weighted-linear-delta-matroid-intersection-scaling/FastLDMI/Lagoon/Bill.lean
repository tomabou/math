import FastLDMI.Lagoon.Case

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


include z g₀
theorem bill (w₀ : Axis U) (k₀ p₀ : U) :
    (install w₀ d π k₀ p₀ p (Quay.full B A p N o W)).time ≤
      11000*(d.len+1)+5*(d.len+1)*(rods k₀ p₀ π W).length := by
  have h : w₀.len ≤ d.len := by
    rw [Axis.length_eq,Axis.length_eq];exact Fintype.card_le_of_injective _ g₀.inj
  have y := z.dim
  have t := (Reef.length_le _).trans (z.mass true)
  have x := Fen.Code.order_le (w:=w₀) (π:=π) (k:=k₀) (p:=p₀) (W:=W.1)
  have l := Cay.Code.badge_le (w:=w₀) (π:=π) (k:=k₀) (p:=p₀) (W:=W.1)
  have u := Cay.Code.prune_le (π:=π) (h:=Cay.busy π k₀ p₀ W.1) (Y:=page true B A N p W)
  have v := stubs_le d p (flat N) o π (Cay.busy π k₀ p₀ W.1) (page true B A N p W)
  have e := Nat.mul_le_mul_right (rods k₀ p₀ π W).length
    (show 4+w₀.len*5 ≤ 5*(d.len+1) by omega)
  simp only [install,Quay.full,Quay.sheets,pack,Pulse.bind_val,Pulse.ref_val,Pulse.bind_time,
    Pulse.ref_time,Pulse.fst,Pulse.snd,Pulse.join,Cay.Code.badge_val]
  unfold rods at *
  omega


end
end FastLDMI.Lagoon
