import FastLDMI.Shoal.Best

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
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


def strip (A : Site V K) (u : Finset V) := { A with zone := A.zone \ u }

/-- Cutting away failed sites turns the next comparison into an
ordinary two-terminal problem. -/
structure Strip (h q : V → V) (B : Matrix V V K) (A : Site V K)
    (g : V → K) (u : Finset V) : Prop where
  ended : Coast.Later h B A g u
  mirror : Mirror h q (A.zone \ u)

namespace Strip
variable (c : Strip h q B A g u)
include c

theorem fail (y : Arms.Later q B (strip A u) g (s ∪ ∅)) :
    Coast.Later h B A g (s ∪ u) := by
  intro t m b k
  have e : Disjoint t u := by_contra fun w => c.ended t m w k
  have v : t ⊆ A.zone \ u := fun _ a => mem_sdiff.mpr ⟨m.sub a,disjoint_left.mp e a⟩
  rw [union_empty] at y
  exact y t ⟨v,(c.mirror.sub v).shape.mp m.legal,m.nonempty⟩
    (fun x => b (disjoint_union_right.mpr ⟨x,e⟩)) k

theorem restore (n : H ⊆ u) (l : List V)
    (a : Maximal q B (strip A u) g s) :
    Best H l h B A g s := by
  have y : s ⊆ A.zone \ u := a.1.1.sub
  refine ⟨⟨⟨y.trans sdiff_subset,(c.mirror.sub y).shape.mpr a.1.1.whole,a.1.1.nonempty⟩,
    a.1.2⟩,fun t b k => ?_⟩
  have e : Disjoint t u := by_contra fun w => c.ended t k.1 w k.2
  have v : t ⊆ A.zone \ u := fun _ a => mem_sdiff.mpr ⟨k.1.sub a,disjoint_left.mp e a⟩
  exact a.2 _ (fun _ m => b.out _ m (fun j => (mem_sdiff.mp (y m)).2 (n j)))
    ⟨⟨v,(c.mirror.sub v).shape.mp k.1.legal,k.1.nonempty⟩,k.2⟩

end Strip

structure Stages (h q : V → V) (B : Matrix V V K) (A : Site V K)
    (g : V → K) (v : I → V → K) (d₀ : I → Finset V) (M : List (Band I V K))
    (s : Finset V) (C : Board I K) : Prop where
  calm : Calm h B A.zone
  active : Bright h B A
  route : Coast.Route h q B A (sites M) s
  ready : Ready q B v d₀ M
  aligned : Aligned M
  screen : Screen B A.normal v M C
  upper : Ordered (cols C v g)
  ended : Coast.Later h B A g s


end
end FastLDMI.Shoal
