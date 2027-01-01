import FastLDMI.Lagoon.Lines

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

theorem bounded (u₁ : u ∈ page true B A N p W) :
    Scoped A.zone Q (norm p v F u) :=
  z.priced b₀ a₀ (z.path.sub.subset u₁)

theorem within (k₀ p₀ : U) (e : u ∈ page true B A N p W) (x : ι i₀ ∉ A.zone) :
    (ink ι π k₀ p₀ p v F j₀ u₀ W u).vec i₀ = 0 := by
  simp only [ink,Cay.vector]
  cases y : Cay.name π k₀ p₀ W.1 u with
  | none => exact (bounded (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) e).1 _ x
  | some i =>
    obtain ⟨_,_,_,h,_⟩ := index (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) e y
    obtain ⟨_,_,_,r⟩ := z.fixed b₀ a₀
    have s (j) : Fen.roots ι (Basin.place p v) j i₀ = 0 := by
      simp only [Fen.roots,Fen.widen,Function.comp_apply]
      split
      · exact r _ _ x
      rfl
    have t : i₀ ≠ i := fun w => x (w.symm ▸ h)
    have zero (D : List (Jet.Rod U K)) :
        Resin.effects D (Fen.roots ι (Basin.place p v)) i i₀ = 0 := by
      induction D with
      | nil => simp [Resin.effects]
      | cons y D ih =>
        unfold Resin.effects at *
        simp only [List.map_cons,List.sum_cons,Pi.add_apply,Pi.smul_apply,s,smul_zero,ih,zero_add]
    simp [Resin.column,t,zero]

theorem hue (k₀ p₀ : U) (e : u ∈ page true B A N p W) :
    ∃ t, Fen.colored price t (ink ι π k₀ p₀ p v F j₀ u₀ W u).vec ∧ ∀ i, (ink ι π k₀ p₀ p v F j₀ u₀ W u).name = some i → price i = t := by
  simp only [ink,Cay.vector]
  cases y : Cay.name π k₀ p₀ W.1 u with
  | none =>
    obtain ⟨t,v⟩ := Fen.color (bounded (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) e)
    exact ⟨t,fun i q => (g₀.level i).symm.trans (v _ q),by simp⟩
  | some i =>
    obtain ⟨_,r⟩ := sources (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)
    have g := ready (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k₀ p₀ r
    exact ⟨price i,Resin.hue_column g (v₀:=Fen.roots ι (Basin.place p v)) r i,by simp⟩


end
end FastLDMI.Lagoon
