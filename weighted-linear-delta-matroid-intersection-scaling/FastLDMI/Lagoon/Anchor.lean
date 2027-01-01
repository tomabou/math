import FastLDMI.Cay.Sense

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


structure Place (S : Slots U) (price : U → ℤ) (ι : U → V) (π : V → U)
    (δ : Finset V) (l : List V) (Q : V → ℤ) : Prop extends Fen.Frame δ ι π where
  level : ∀ i, Q (ι i) = price i
  sorted : ∀ i ∈ l, ∀ j ∈ l, l.idxOf i < l.idxOf j → S.height (π j) < S.height (π i)

variable {g₀ : Place S price ι π δ l Q} {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}

include g₀ z b₀ a₀

theorem station :
    Cay.Seal S price ι π δ l (gap a) (Basin.place p v) F W.1 Q (close a B A (flat N) p)
      (lights (close a B A (flat N) p)) (live d δ m a N) (visible o) W.2 := by
  obtain ⟨τ,j,q,_⟩ := z.path.path
  refine ⟨⟨g₀.toFrame,z.order,z.fielding.row.long.tail,?_,g₀.sorted,z.image d,
    ?_,fun _ => rfl,g₀.level,?_⟩,⟨_,_,_,_,q⟩,Cay.unique z.useful⟩
  · intro i t y
    have u := (z.fielding.mem i).mp t
    exact z.pins.free i (z.plan.key i u.1) y u.1
  · exact fun x => (z.relay.guard (z.image d) (Fen.clean _ _ x)).1
  · exact fun y t => ⟨_,z.priced b₀ a₀ (z.path.sub.subset (List.mem_append_left _ t))⟩

theorem sources :
    ∃ b : ℕ → ℤ, ∀ j, Fen.colored price (b j) (Fen.roots ι (Basin.place p v) j) := by
  obtain ⟨_,_,g,e⟩ := z.fixed b₀ a₀
  exact Fen.colored_sources (d:=g₀.toFrame) (q₀:=g₀.level) (t:=A.zone)
    (fun i => ⟨e i,(g i).mono⟩)

omit g₀ z b₀ a₀ in
def rods (k₀ p₀ : U) (π : V → U) (W : Heap a n V K) :=
  Resin.rods (Fen.drops π k₀ p₀ W.1) (Resin.zero K)

theorem ready (k₀ p₀ : U) (h : ∀ j, Fen.colored price (c₀ j) (Fen.roots ι (Basin.place p v) j)) :
    Resin.Ready (Fen.data S price ι π δ l (gap a) (Basin.place p v) F W.1 c₀)
      (Fen.drops π k₀ p₀ W.1) (rods k₀ p₀ π W) := by
  obtain ⟨τ,j,q,_⟩ := z.path.path
  exact (station (z:=z) (a₀:=a₀) (b₀:=b₀) (g₀:=g₀)).ready _ _ q h


end
end FastLDMI.Lagoon
