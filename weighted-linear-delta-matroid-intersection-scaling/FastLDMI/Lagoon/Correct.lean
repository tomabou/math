import FastLDMI.Lagoon.Zone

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


include z g₀ a₀ b₀

theorem correct (k₀ p₀ : U) : Correct (frame S price k₀ p₀ ι π δ m h B H l) A (data ι π k₀ p₀ B A N p v F j₀ u₀ W) := by
  refine ⟨live_rows (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) _ _,?_,?_,miss (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀),fun _ _ => guide (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) _,?_,?_,?_,?_,?_,?_,
    fun _ _ => line (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀),?_⟩
  · intro e y i v₁
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp y
    exact by_contra fun k => v₁ (within (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) _ _ m k)
  · intro e y
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp y
    exact hue (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) _ _ m
  · rintro i ⟨e,y,n⟩
    obtain ⟨u,k,rfl⟩ := List.mem_map.mp y
    obtain ⟨j,t,r,f,_⟩ := index (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k (i₀:=i) (k₀:=k₀) (p₀:=p₀) n
    exact ⟨j,t,r,f⟩
  · intro P e R u i m j w
    obtain ⟨P,v₁,R,x,rfl,rfl,rfl⟩ := Crag.mapped u
    obtain ⟨e,n,y⟩ := w
    obtain ⟨v₂,q,rfl⟩ := List.mem_map.mp n
    exact below (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (pos:=x) (mark:=m) q y
  · intro P e R u i m x y
    obtain ⟨P,v₁,R,j,rfl,rfl,rfl⟩ := Crag.mapped u
    exact early (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (pos:=j) (mark:=m) x (Crag.hush_map.mp y)
  · intro e y i n x
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp y
    have e := (station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)).ordinary (g:=u) (i:=i) (k:=k₀) (p:=p₀)
      (x:=x) (D:=rods k₀ p₀ π W) n
    rw [show Fen.cash δ π (Basin.place p v) x = (data ι π k₀ p₀ B A N p v F j₀ u₀ W).cash x from
      funext (Fen.cash_eq (d:=g₀.toFrame) x)] at e
    exact e
  · intro i y e b
    simp only [data,side] at b
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp b
    have q := hides (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (m₀:=active y) h
    have l : Cay.name π k₀ p₀ W.1 u = none := Option.isNone_iff_eq_none.mp (List.mem_filter.mp h).2
    simp only [ink,Cay.vector,l];exact q
  · intro i y j
    exact free (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (m₀:=active y) j
  intro w
  exact (disjoint_left.mp w (z.plan.sub (mem_union_left _ z.fielding.pivot))
    z.fielding.pivot).elim


end
end FastLDMI.Lagoon
