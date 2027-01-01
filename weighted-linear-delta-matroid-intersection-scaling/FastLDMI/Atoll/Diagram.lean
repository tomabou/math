import FastLDMI.Atoll.Spare

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Atoll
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

open Wave Reef
variable {p₀ k₀ : I} {U J : Finset I} {T : List (I × I)}
    {z : Stop V n → Column I K} {b : Stop V n → Bool}
    {W : List (Stop V n × Note I K)} {Z : Footer I K}
    {c : Cell (Stop V n) I K} {o : Order I}
    {u₀ : I → V → K} {x₀ : Column I K}


def fresh (F : Book V K n) (g : V → K) (e : Stop V n) := g ⬝ᵥ col F e

structure Echo (B : Matrix V V K) (f : V → K) (M : List (Band I V K))
    (x : V → K) (t : Column I K) : Prop where
  top : t.head = f ⬝ᵥ x
  row : ∀ X ∈ M, ∀ j ∈ X.via, t.row j = B X.site.pivot ⬝ᵥ x
  thin : ∀ j, t.row j ≠ 0 → ∃ X ∈ M, j ∈ X.via

variable [DecidableEq K]
structure Diagram (B : Matrix V V K) (A : Site V K) (p : V)
    (M : List (Band I V K)) (F : Book V K n) (v : I → V → K)
    (C : Board I K) (J : Finset I) (p₀ k₀ : I) (z : Stop V n → Column I K) : Prop where
  dock : Dock C J p₀ k₀
  space : Spare M k₀
  hub : v p₀ = unitVec K p
  hole : v k₀ = 0
  screen : Screen B A.normal v M C
  fixed : Echo B A.normal M (unitVec K p) ⟨C.1 p₀,C.2 p₀⟩
  column : ∀ e, Echo B A.normal M (col F e) (z e)
  light : ∀ e, New J k₀ (z e) (lit (z e))

namespace Diagram
variable (y₀ : Diagram B A p M F v C J p₀ k₀ z)
include y₀

theorem valid (g : V → K) :
    On C J k₀ (TF.row v g) (univ.erase k₀) id := by
  have m := y₀.dock
  have k : TF.row v g k₀ = 0 := by rw [TF.row,y₀.hole,dotProduct_zero]
  exact Wave.start m k

theorem check (g : V → K) (e : Stop V n) :
    let a := view (symbols (Wave.put C k₀ (z e))) (Wave.next k₀ (TF.row v g) (fresh F g e))
    Ordered a ∧ Reflect B A.normal g M (a p₀) (unitVec K p) ∧
    Reflect B A.normal g M (a k₀) (col F e) ∧
    Bound M univ (a p₀) ∧ Bound M univ (a k₀) := by
  refine ⟨(insert_base y₀.dock (y₀.light e) _ _).upper,?_⟩
  dsimp only
  rw [put_eq (y₀.dock.ne y₀.dock.hub),put_self]
  refine ⟨⟨y₀.fixed.top,?_,y₀.fixed.row⟩,
    ⟨(y₀.column e).top,rfl,(y₀.column e).row⟩,
    fun j _ => y₀.fixed.thin j,fun j _ => (y₀.column e).thin j⟩
  exact congrArg (g ⬝ᵥ ·) y₀.hub

end Diagram


end
end FastLDMI.Atoll
