import FastLDMI.Lagoon.Earlier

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


variable {rec₀ : Record U K} {J₀ : List U}

include z g₀ a₀ b₀

theorem closed (c₀ : ℕ → ℤ) (x₀ : U → K)
    (pos : page true B A N p W = P₁ ++ u :: R₁) (mark : Cay.name π k₀ p₀ W.1 u = some i₀) :
    (Fen.data S price ι π δ l (gap a) (Basin.place p v) F W.1 c₀).done i₀ x₀ ↔
      Hush (act x₀) (P₁.map (ink ι π k₀ p₀ p v F j₀ u₀ W)) ∧ act x₀ (ink ι π k₀ p₀ p v F j₀ u₀ W u) = 0 := by
  have x := ((station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)).clock (pos:=pos) (mark:=mark) c₀ x₀).2
  have r := normal (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k₀ p₀ x₀
  rw [x,Crag.hush_map,←r.initial pos]
  exact and_congr_right fun h => r _ _ _ pos h

theorem line (b : Barrier (data ι π k₀ p₀ B A N p v F j₀ u₀ W).entries rec₀ J₀) :
    Jet.Line S price rec₀ J₀ (rods k₀ p₀ π W) := by
  obtain ⟨c₀,h⟩ := sources (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)
  have e := station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)
  apply (ready (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k₀ p₀ h).line
  · intro i x
    obtain ⟨e₁,y,s⟩ := e.named x
    exact b.outside _ ⟨_,List.mem_map_of_mem y,s⟩
  · intro i x r f
    obtain ⟨e₁,y,s⟩ := e.named x
    obtain ⟨P,R,u⟩ := List.mem_iff_append.mp (show e₁ ∈ page true B A N p W from y)
    apply (closed (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) c₀ r u s).mpr
    exact b.down _ _ (R.map (ink ι π k₀ p₀ p v F j₀ u₀ W))
      (by simp only [data,u,List.map_append,List.map_cons]) _ s _ f
  intro i x
  rintro ⟨r,d,t⟩
  obtain ⟨e₁,y,s⟩ := e.named x
  obtain ⟨P,R,u⟩ := List.mem_iff_append.mp (show e₁ ∈ page true B A N p W from y)
  obtain ⟨j,l⟩ := (closed (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) c₀ r u s).mp d
  exact b.up _ _ (R.map (ink ι π k₀ p₀ p v F j₀ u₀ W))
    (by simp only [data,u,List.map_append,List.map_cons]) _ s _ j l t


end
end FastLDMI.Lagoon
