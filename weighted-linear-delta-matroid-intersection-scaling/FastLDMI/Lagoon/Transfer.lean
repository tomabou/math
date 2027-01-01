import FastLDMI.Lagoon.Ink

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


include z g₀ a₀ b₀
theorem normal (k₀ p₀ : U) (x₀ : U → K) :
    Cay.Same (sig p v F (Fen.fill δ π x₀)) (act x₀ ∘ ink ι π k₀ p₀ p v F j₀ u₀ W)
      (page true B A N p W) := by
  obtain ⟨_,r⟩ := sources (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)
  exact (station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)).normalized (wd:=ready (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k₀ p₀ r) x₀

theorem live_rows (k₀ p₀ : U) :
    Useful (fun _ => True) act (data ι π k₀ p₀ B A N p v F j₀ u₀ W).entries := by
  intro P e R h
  obtain ⟨D,u,E,y,rfl,rfl,rfl⟩ := Crag.mapped h
  obtain ⟨g,b,q,t⟩ := z.useful _ _ _ y
  have a := normal (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k₀ p₀ (g ∘ ι)
  rw [g₀.extend b] at a
  exact ⟨_,trivial,Crag.hush_map.mpr ((a.initial y).mp q),mt (a D u E y q).mpr t⟩

theorem miss (x₀ : U → K) (v₀ : Hush (act x₀) (data ι π k₀ p₀ B A N p v F j₀ u₀ W).entries) :
    ¬sees h B A.zone A.normal (Fen.fill δ π x₀) := by
  have a := normal (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k₀ p₀ x₀
  exact z.relay.silent (z.image d) (Fen.clean _ _ _)
    ((Cay.Same.hush (Z:=[]) (by rw [List.append_nil];exact a)).mpr (Crag.hush_map.mp v₀))

theorem guide (x₀ : U → K) (y : First (act x₀) k₁ (data ι π k₀ p₀ B A N p v F j₀ u₀ W).entries) :
    Best H l h B A (Fen.fill δ π x₀) k₁.pick := by
  obtain ⟨u,f,rfl⟩ := Crag.first_map.mp y
  have i := normal (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k₀ p₀ x₀
  exact (z.relay.first (z.image d) (Fen.clean _ _ _) (i.first.mpr f) (standardOrder (a+2))).1


end
end FastLDMI.Lagoon
