import FastLDMI.Crag.Mapped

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


def frame (S : Slots U) (price : U → ℤ) (k₀ p₀ : U) (ι : U → V) (π : V → U)
    (δ : Finset V) (m h : V → V) (B : Matrix V V K) (H : Finset V) (l : List V) :
    Context U V K := ⟨S,price,k₀,p₀,ι,π,δ,m,h,B,H,l⟩

def ink (ι : U → V) (π : V → U) (k₀ p₀ : U) (p : V) (v : Fin a → V → K)
    (F : TF.Book V K n) (j₀ : Fin n → V) (u₀ : Fin a → Finset V) (W : Heap a n V K)
    (u : Event a n V K) : Ink U V K :=
  ⟨Cay.name π k₀ p₀ W.1 u,
   Cay.vector ι π k₀ p₀ W.1 (gap a) (Basin.place p v) F (rods k₀ p₀ π W) u,
   Basin.read p F j₀ u₀ (standardOrder (a+2)) u⟩

def data (ι : U → V) (π : V → U) (k₀ p₀ : U) (B : Matrix V V K)
    (A : Site V K) (N : List (Block V K)) (p : V) (v : Fin a → V → K)
    (F : TF.Book V K n) (j₀ : Fin n → V) (u₀ : Fin a → Finset V) (W : Heap a n V K) :
    Ledger U V K :=
  ⟨(page true B A N p W).map (ink ι π k₀ p₀ p v F j₀ u₀ W),
   rods k₀ p₀ π W,Fen.roots ι (Basin.place p v)⟩

theorem active (m : occurs (E.map (ink ι π k₀ p₀ p v F j₀ u₀ W)) i₀) :
    marked π k₀ p₀ W i₀ := by
  obtain ⟨e,v,h⟩ := m
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp v
  exact Cay.is_busy.mpr (Cay.marked (g:=g) h)

theorem side :
    special (E.map (ink ι π k₀ p₀ p v F j₀ u₀ W)) =
    (Cay.side π k₀ p₀ W.1 E).map (ink ι π k₀ p₀ p v F j₀ u₀ W) := by
  rw [special_map];rfl


end
end FastLDMI.Lagoon
