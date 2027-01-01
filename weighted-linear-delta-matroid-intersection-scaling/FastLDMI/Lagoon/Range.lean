import FastLDMI.Lagoon.Independence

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


variable {m₀ : marked π k₀ p₀ W i₀}

include z g₀ a₀ b₀ m₀

theorem place : ι i₀ ∈ l ∧ i₀ ≠ k₀ ∧ i₀ ≠ p₀ := by
  obtain ⟨⟨e,r⟩,h,x⟩ := Fen.dropped.mp (Cay.is_busy.mp m₀)
  obtain ⟨_,w,_,n⟩ := (station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)).real h x
  exact ⟨w,n⟩

theorem hides (j : u ∈ Cay.side π k₀ p₀ W.1 (page true B A N p W)) :
    norm p v F u (ι i₀) = 0 := by
  have n := (List.mem_filter.mp j).2
  refine vanishes (w:=z.toFit) (place (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (m₀:=m₀)).1 ?_
  intro e
  change Cay.busy _ _ _ _ _ = true at m₀
  simp [Cay.name,e,Cay.index,g₀.back,m₀] at n

theorem free (j : ℕ) : Fen.roots ι (Basin.place p v) j i₀ = 0 := by
  have y := (place (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (m₀:=m₀)).1
  unfold Fen.roots Fen.widen
  simp only [Function.comp_apply]
  split
  · exact apart (w:=z.toFit) y _
  rfl


end
end FastLDMI.Lagoon
