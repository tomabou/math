import FastLDMI.Shoal.Strip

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

namespace Stages


theorem gate (b : Stages h q B A g v d₀ (L₀ ++ X₀ :: N₀) s C)
    (n : Lane h q B A.zone (sites L₀) (X₀.site.zone ∪ u))
    (k : Disjoint X₀.site.zone u)
    (w : Lane h q B A.zone (sites (L₀ ++ [X₀])) u)
    (e : Coast.Later h B A g u) :
    Gate q B (strip A u) g v d₀ L₀ X₀ ∅ C := by
  have y : X₀ ∈ L₀ ++ X₀ :: N₀ := by simp
  have j : X₀.site ∈ sites (L₀ ++ X₀ :: N₀) := List.mem_map_of_mem y
  have a := (b.route.lane.journey.member j).1
  have r := b.route.lane.member j
  have ex := b.route.exit (sites L₀) X₀.site (sites N₀)
    (by simp [sites])
  refine ⟨w.clean b.calm,?_,(r.bright Subset.rfl).mp a,?_,ex.wall b.calm b.active n a r e,
    fun _ o => b.ready _ (List.mem_append_left _ o),b.ready _ y,
    b.aligned.split.1,?_,b.upper⟩
  · have m := n.trim (u := u) subset_union_right
    rw [union_sdiff_cancel_right k,← union_empty X₀.site.zone] at m
    exact m
  · exact fun _ _ m => (m (disjoint_empty_right _)).elim
  have v' := b.screen
  rw [←List.singleton_append,←List.append_assoc] at v'
  exact v'.front

theorem enter (b : Stages h q B A g v d₀ (L₀ ++ X₀ :: N₀) s C)
    (n : Lane h q B A.zone (sites L₀) (X₀.site.zone ∪ u))
    (a : Bright h B X₀.site)
    (k : Cross B X₀.site.zone u X₀.site.normal (B X₀.site.pivot)) :
    Lane h q B A.zone (sites (L₀ ++ [X₀])) u := by
  rw [sites,List.map_append,List.map_singleton]
  apply n.join
  have y : X₀ ∈ L₀ ++ X₀ :: N₀ := by simp
  have j : X₀.site ∈ sites (L₀ ++ X₀ :: N₀) := List.mem_map_of_mem y
  exact ⟨.cons a rfl k (.nil _), by rw [union_sdiff_cancel_right k.disjoint];exact b.route.lane.member j⟩

end Stages


end
end FastLDMI.Shoal
