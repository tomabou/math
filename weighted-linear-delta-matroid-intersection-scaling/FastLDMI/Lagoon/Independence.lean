import FastLDMI.Lagoon.Values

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


def marked (π : V → U) (k₀ p₀ : U) (W : Heap a n V K) :=
  Cay.busy π k₀ p₀ W.1

variable {i : V}

include w

theorem apart (m : i ∈ l) (j : Seat a) : Basin.place p v j i = 0 := by
  obtain ⟨h,n⟩ := (w.fielding.mem i).mp m
  rcases Basin.split j with ⟨y,rfl⟩|rfl|rfl
  · rw [Basin.place,at_seat]
    exact w.links.supported w.march (Nat.zero_le _) _ (fun q => (mem_sdiff.mp q).2 (mem_union_left _ h))
  · rw [Basin.place,at_hub]
    simp [n,n.symm]
  rw [Basin.place,at_gap];rfl

theorem fresh (m : i ∈ l) (z : e ≠ .inr i) : Stop.col F e i = 0 := by
  obtain ⟨u,_⟩ := (w.fielding.mem i).mp m
  cases e with
  | inl j => exact w.book.inside j _ (disjoint_left.mp w.plan.tail.sep u)
  | inr j =>
    have g : j ≠ i := fun y => z (by rw [y])
    simp [Stop.col,g,g.symm]

theorem vanishes (m : i ∈ l) (z : u.key ≠ some (.inr i)) :
    norm p v F u i = 0 := by
  let y := match u.key with
    | .none => Basin.place p v
    | .some e => Function.update (Basin.place p v) (gap a) (Stop.col F e)
  have e (j) : y j i = 0 := by
    unfold y
    cases h : u.key with
    | none => exact apart (w:=w) m j
    | some e =>
      dsimp only
      by_cases t : j = gap a
      · subst j
        rw [Function.update_self]
        exact fresh (w:=w) m (fun k => z (by rw [h,k]))
      rw [Function.update_of_ne t]
      exact apart (w:=w) m j
  change TF.linear y u.label.2.f i = 0
  generalize u.label.2.f = g
  induction g with
  | read j => exact e j
  | mix _ _ _ _ t t' => simp [TF.linear,t,t']


end
end FastLDMI.Lagoon
