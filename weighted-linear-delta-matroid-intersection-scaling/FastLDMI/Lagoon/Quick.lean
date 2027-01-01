import FastLDMI.Lagoon.Stubs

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

theorem thin (k₀ p₀ : U) :
    (data ι π k₀ p₀ B A N p v F j₀ u₀ W).entries.length ≤ 120*(d.len+1) ∧
    (special (data ι π k₀ p₀ B A N p v F j₀ u₀ W).entries).length ≤ Cove.rate k c*(r.length+1) := by
  have t := z.count
  have y := Cay.bound (d₁:=station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)) (k:=k₀) (p:=p₀) z.path
  simp only [data,side,List.length_map]
  refine ⟨(Reef.length_le _).trans (z.mass true),(Reef.length_le _).trans (y.trans ?_)⟩
  unfold Cove.rate;ring_nf;omega

theorem quick (k₀ p₀ : U) (x₀ : U → K) :
    let L := data ι π k₀ p₀ B A N p v F j₀ u₀ W
    (values p (flat N) o (Cay.side π k₀ p₀ W.1 (page true B A N p W)) (Fen.fill δ π x₀)).Ensures
      (fun z => z.1 = (special L.entries).map (act x₀) ∧
        ∀ w ∈ L.rods, z.2 w.key = L.cash x₀ w.key) (Cove.rate k c*(r.length+1)) := by
  have g : blank (erased δ m A.zone) (Fen.fill δ π x₀) := fun i y =>
    Fen.clean _ _ _ _ (mem_filter.mp y).2.1
  have v₁ := Cay.bound (d₁:=station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)) (k:=k₀) (p:=p₀) z.path
  have y := time (w:=z.toFit) (Fen.fill δ π x₀) v₁
  refine ⟨?_,y.trans (Nat.mul_le_mul_right _ (by unfold Cove.rate fee;omega))⟩
  simp only [Lagoon.exact (w:=z.toFit) g,data,side,List.map_map]
  refine ⟨List.map_congr_left ?_,fun _ _ => Fen.cash_eq (d:=g₀.toFrame) x₀ _⟩
  intro u t
  have n : Cay.name π k₀ p₀ W.1 u = none := Option.isNone_iff_eq_none.mp (List.mem_filter.mp t).2
  exact ((station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)).direct (D:=rods k₀ p₀ π W) (x:=x₀) n).symm


end
end FastLDMI.Lagoon
