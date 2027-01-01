import FastLDMI.Window.Tourney.Plant

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}
variable {x y : Heap V}

variable {test : V × V → Result Bool}

variable [Fintype V] {p p' : V → Result Bool} {F G : Finset V} {v : Axis V}


def search (v : Axis V) (p p' : V → Result Bool) (q : V → ℤ)
    (g : V → V → Result ℤ) (test : V × V → Result Bool) (u : ℤ) :=
  let t := plant v p p' q g
  let r := discover g test u (v.len*v.len) t.value
  (⟨r.value,t.cost+r.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.mul,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result ℤ)

theorem search_ok (v : Axis V) (u₁ : Chooses p F) (v₁ : Chooses p' G)
    (e : Cheap g) (w : ∀ j ∈ G, ∀ i k, q i ≤ q k → (g i j).value ≤ (g k j).value)
    (c₀ : ∀ r ∈ grid q F G, (test r).cost ≤ b) (u : ℤ) :
    let y := search v p p' q g test u
    Frontier g test (grid q F G) u y.value ∧
    y.cost ≤ 1300*(b+v.len.log2+1)*(v.len+1+(visited g (grid q F G) y.value).card) := by
  obtain ⟨a,k⟩ := plant_ok v u₁ v₁ e w
  have z : (grid q F G).card ≤ v.len*v.len := by
    rw [v.length_eq]
    apply le_trans (card_filter_le _ _)
    rw [card_product]
    exact Nat.mul_le_mul (card_le_univ _) (card_le_univ _)
  obtain ⟨s₀,s₁⟩ := discover_ok (u:=u) e c₀ a z
  refine ⟨s₀,?_⟩
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add k s₁) 30)
  dsimp only [search,tariff]
  ring_nf
  omega

end Tourney

end
end FastLDMI.Gliding
