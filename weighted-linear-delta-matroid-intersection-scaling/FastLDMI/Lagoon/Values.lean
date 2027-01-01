import FastLDMI.Lagoon.Anchor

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


/-- The Fin index and its natural address are the same array slot.
The caller proves that all source addresses read are in bounds. -/
def values (p : V) (Z : List (TF.Entry V K)) (o : Many.Extended.Reply V K)
    (E : List (Event a n V K)) (g : V → K) := do
  let ρ ← Cove.dock a p Z g
  let ξ ← Quay.values n o g
  let u ← Cay.Code.sampleAll (Quay.row a) (gap a) ρ g ξ E
  Pulse.join u (Fen.widen ρ 0)

def fee (k c : ℕ) := Tree.port k+c+14000

include w
theorem exact (b : blank (erased δ m A.zone) g) :
    (values p (flat N) o E g).val =
      (E.map (sig p v F g),Fen.widen (TF.row (Basin.place p v) g) 0) := by
  have j := Quay.values_eq (w:=w) (g:=g) (fun i y =>
    b i (erased_mono (subset_union_right.trans w.plan.sub) y))
  have t : (Sum.elim (fun i => g ⬝ᵥ F.arm i) g) = Atoll.fresh F g := by
    funext i;cases i with
    | inl => rfl
    | inr i => exact (Star.dot_unit i g).symm
  simp only [values,Pulse.bind_val,Pulse.join,Cove.dock_val (w:=w) b,j,
    Cay.Code.sampleAll_ok.1,t]
  rfl

theorem time (g : V → K) (z : Reef.mass E ≤ 90*(a+2+n+1)) :
    (values p (flat N) o E g).time ≤ fee k c*(r.length+1) := by
  have t := w.count
  have h := Cay.Code.sampleAll_ok (w:=Quay.row a) (β:=gap a)
    (ρ:=(Cove.dock a p (flat N) g).val) (u:=g) (h:=(Quay.values n o g).val) (Y:=E)
  have j := Quay.values_le (w:=w) g
  have u := Cove.dock_time (w:=w) g
  have := Nat.mul_le_mul_left (Tree.port k) (show a ≤ r.length by omega)
  have := Nat.mul_le_mul_left c (show n ≤ r.length by omega)
  simp only [values,Pulse.bind_time,Pulse.join,fee]
  ring_nf at j u ⊢
  omega


end
end FastLDMI.Lagoon
