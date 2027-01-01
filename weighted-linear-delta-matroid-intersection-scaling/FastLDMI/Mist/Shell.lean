import FastLDMI.Mist.Light

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Mist
open Arms Polar Port Gale Coast Star
open Arms.Portal Shoal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}

open Wave Reef Atoll
variable {p₀ k₀ : I} {U J : Finset I} {T : List (I × I)}
    {z : Stop V n → Column I K} {b : Stop V n → Bool}
    {W : List (Stop V n × Note I K)} {Z : Footer I K}
    {c : Cell (Stop V n) I K} {o : Order I}
    {u₀ : I → V → K} {x₀ : Column I K}

variable [DecidableEq K]


variable {δ : Finset V} {ρ : I → K} {ξ : Stop V n → K}

variable {r₀ : Panel h q B A p H l r M t m F j₀ v d₀}


structure Shell (B : Matrix V V K) (A : Site V K) (p : V)
    (M : List (Band I V K)) (v : I → V → K) (C : Board I K) (p₀ k₀ : I) : Prop where
  last : ∀ i, i ≤ k₀
  sep : p₀ < k₀
  early : ∀ X ∈ M, ∀ i ∈ X.full, i < p₀
  total : ∀ i, i ≠ p₀ → i ≠ k₀ → ∃ X ∈ M, i ∈ X.full
  hub : v p₀ = unitVec K p
  hole : v k₀ = 0
  screen : Screen B A.normal v M C
  fixed : Echo B A.normal M (unitVec K p) ⟨C.1 p₀,C.2 p₀⟩
  gap : C.1 k₀ = 0 ∧ ∀ j, C.2 k₀ j = 0

variable {u₁ : Shell B A p M v C p₀ k₀}
include u₁

omit [Fintype I] [DecidableEq K] in
theorem space : Spare M k₀ := fun _ y k =>
  (u₁.early _ y _ k).not_ge u₁.sep.le

include r₀

theorem hub : p₀ ∈ lights C := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! y
  apply Shoal.port r₀.plan 0
  refine silent q (Portal.start A.normal 0) (x := unitVec K p)
    (show A.normal ⬝ᵥ unitVec K p = 0 from u₁.fixed.top.symm.trans y.1) ?_
  intro X j
  obtain ⟨Y,u,rfl⟩ := List.mem_map.mp j
  obtain ⟨i,m⟩ := (site (r₀:=r₀) u).2.2
  exact (u₁.fixed.row Y u i m).symm.trans (y.2 i)

theorem any (h : Echo B A.normal M x x₀) (i : I) (m : x₀.row i ≠ 0) :
    ∃ j ∈ lights C, x₀.row j ≠ 0 := by
  obtain ⟨X,l,y⟩ := h.thin i m
  obtain ⟨j,n,z⟩ := light (r₀:=r₀) u₁.screen l
  exact ⟨j,z,by rwa [h.row X l j n,←h.row X l i y]⟩

theorem new (h : Echo B A.normal M x x₀) : New (lights C) k₀ x₀ (lit x₀) := by
  refine ⟨?_,?_,?_⟩
  · by_contra z
    obtain ⟨X,y,g⟩ := h.thin k₀ z
    exact space (u₁:=u₁) _ y (Band.mem g)
  · intro e
    rcases of_decide_eq_true e with r|⟨i,m⟩
    · exact .inl r
    exact .inr (any (r₀:=r₀) (u₁:=u₁) h i m)
  simp [lit]


end
end FastLDMI.Mist
