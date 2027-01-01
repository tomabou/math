import FastLDMI.Lagoon.Quick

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


/-- Each pair paid here initializes two fields of the closure record. -/
def pack (r : List (Stub U V)) (D : List (Jet.Rod U K))
    (u : (V → K) → Pulse (List K × (ℕ → K))) (v : (V → K) → Pulse (Option (Pull V))) :
    Pulse (Folio U V K) := do
  let f ← Pulse.ref u
  let g ← Pulse.ref v
  let a ← Pulse.join r D
  let b ← Pulse.join f g
  let _ ← Pulse.join a b
  Pulse.ref ⟨r,D,f,g⟩

def install (w₀ : Axis U) (d : Axis V) (π : V → U) (k₀ p₀ : U) (p : V)
    (X : Quay.Atlas V K) := do
  let _ ← Pulse.ref X.a
  let _ ← Pulse.ref X.n
  let L ← Pulse.ref X.U
  let o ← Pulse.ref X.o
  let Z ← Pulse.ref X.Z
  let W ← Pulse.fst Z
  let U ← Pulse.fst W
  let Q ← Pulse.snd Z
  let E ← Pulse.fst Q
  let Y ← Pulse.snd Q
  let D ← Fen.Code.order w₀ π k₀ p₀ U
  let s ← Cay.Code.badge w₀ π k₀ p₀ U
  let F ← Cay.Code.prune π s Y
  let r ← stubs d p L o π s Y
  pack r D (values p L o F) (search d p L o E)

include z g₀ a₀ b₀

theorem installed (w₀ : Axis U) (k₀ p₀ : U) :
    Carries (frame S price k₀ p₀ ι π δ m h B H l) A (data ι π k₀ p₀ B A N p v F j₀ u₀ W)
      (install w₀ d π k₀ p₀ p (Quay.full B A p N o W)).val
      (Cove.rate k c) (d.len+1) (r.length+1) (d.len+1) := by
  simp only [install,Quay.full,Quay.sheets,pack,Pulse.bind_val,Pulse.ref_val,
    Pulse.fst,Pulse.snd,Pulse.join,Fen.Code.order_val,Cay.Code.badge_val,Cay.Code.prune_val]
  refine ⟨correct (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) _ _,(thin (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) _ _).2,rfl,?_,quick (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k₀ p₀,?_⟩
  · exact stubs_ok (z:=z) k₀ p₀ ι π (List.Subset.refl _)
  exact fun _ => search_ok (z:=z) _ _


end
end FastLDMI.Lagoon
