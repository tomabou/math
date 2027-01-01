import FastLDMI.Coast.Pins

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

open Arms.TJ
variable {f : Site V K → V} {l r : List V}

variable {D : Finset V} {m : V → V}


namespace Plan
variable (z : Plan h q B A p H l r P t) (w : Pins h B A.zone H D m)
include z w

theorem ordinary (e : X ∈ P) : TJ.Input q B X D m := by
  have b := z.route.lane.member e
  obtain ⟨a,u,_⟩ := z.route.lane.journey.member e
  have j := w.admit (z.route.row _ e) u z.calm.alt a b
  exact ⟨z.route.lane.clean_site z.calm e,(b.bright Subset.rfl).mp a,(w.sub u).side b,
    j.zero,j.single⟩

theorem many : TJ.Many.Input q B t D m l B := by
  have y := (w.sub z.sub).sparse
  exact z.tail.input y (fun _ i => w.remote _ (z.sub (mem_union_right _ i)))
    (List.nodup_cons.mp z.fielding.row.long).2 z.fielding.mem

omit w
theorem small (e : X ∈ P) : X.zone.card ≤ r.length := by
  have g : X.zone.card ∈ P.map (fun X => X.zone.card) := List.mem_map_of_mem e
  exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ g).trans
    (Nat.le_of_add_right_le z.length)

theorem key (i : V) (g : i ∈ H) : i ∈ A.zone := z.sub (mem_union_left _ g)

theorem away (e : X ∈ P) : Disjoint X.zone H :=
  (z.route.lane.journey.member e).2.2.mono_right subset_union_left

theorem outside (e : X ∈ P) : Disjoint X.zone t :=
  (z.route.lane.journey.member e).2.2.mono_right subset_union_right

end Plan


end
end FastLDMI.Coast
