import FastLDMI.Atoll.Lead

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

variable [DecidableEq K]

variable {y₀ : Relay h q B A p H l r M t m F j₀ v d₀ C J p₀ k₀ z U b T W Z}

variable {δ : Finset V} {ρ : I → K} {ξ : Stop V n → K}


open TJ

structure Image (δ : Finset V) (l : List V) (v : I → V → K) (F : Book V K n)
    (U : Finset I) (b : Stop V n → Bool) : Prop where
  restrict : ∀ g, blank δ g → Cull.Allowed U (TF.row v g) ∧ Allow b (fresh F g)
  extend : ∀ ρ, Cull.Allowed U ρ → ∀ x, Allow b x →
    ∃ g, blank δ g ∧ TF.row v g = ρ ∧ ∀ e, ok l e → fresh F g e = x e

omit [DecidableEq K] [Fintype I] in
theorem agree (d : W.map Prod.fst = line n l) {b' : Bool}
    (r : ∀ e, ok l e → fresh F g e = ξ e) (m : c ∈ Reef.all b' C W Z) :
    score k₀ ρ (fresh F g) c = score k₀ ρ ξ c := by
  rcases List.mem_append.mp m with j|j
  · obtain ⟨⟨e,o⟩,t,w⟩ := List.mem_flatMap.mp j
    obtain ⟨x,y,rfl⟩ := List.mem_map.mp w
    have u : ok l e := mem_line.mp (by rw [←d];exact List.mem_map_of_mem (f:=Prod.fst) t)
    simp [Reef.score,feed,r _ u]
  obtain ⟨x,y,rfl⟩ := List.mem_map.mp j
  rfl

namespace Relay
include y₀

theorem useful (a : Image δ l v F U b) :
    Useful (blank δ) (val k₀ v F) (Reef.all true C W Z) := by
  intro t c u q
  obtain ⟨⟨ρ,ξ⟩,⟨g₁,g₂⟩,j,o⟩ := y₀.path.use _ _ _ q
  obtain ⟨r,e,y,k⟩ := a.extend _ g₁ _ g₂
  refine ⟨r,e,?_,?_⟩
  · intro x m
    rw [val,y,agree y₀.order k (show x ∈ Reef.all true C W Z by
      rw [q];exact List.mem_append_left _ m)]
    exact j x m
  rw [val,y,agree y₀.order k (show c ∈ Reef.all true C W Z by rw [q];simp)]
  exact o

theorem guard (a : Image δ l v F U b) (j : blank δ g) :
    Wave.Printed C J k₀ (Reef.init k₀ U) (TF.row v g) ∧ GoodOn b W (fresh F g) :=
  ⟨⟨y₀.diagram.valid _,fun i _ => (a.restrict _ j).1 i⟩,(a.restrict _ j).2.on⟩

end Relay


end
end FastLDMI.Atoll
