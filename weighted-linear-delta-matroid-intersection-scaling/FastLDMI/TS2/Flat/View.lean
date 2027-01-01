import FastLDMI.TS2.Fetch.Series
import FastLDMI.Pulse.Task

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

/-- Each reported zone is detected by a test supported on the zone.
This property persists as the zones are removed in contact order. -/
structure View (h : V → V) (B : Matrix V V K) (s : Finset V)
    (f : V → K) (P : List (Site V K)) (u : Finset V) : Prop where
  clean : Clean h B s
  march : March h B s P u
  source : ∀ X ∈ P, X.off f
  blank : ∀ i ∈ u, f i = 0
  reach : ∀ X ∈ P, ∃ r, Supp X.zone r ∧ hit h B s f r

theorem address (v : Binary h) (x : X.Active h B) :
    ∃ r : V → K, Supp X.zone r ∧ ¬ X.off r := by
  have y := x.whole.even v
  have n := card_pos.mpr (show X.zone.Nonempty from ⟨_,x.mem⟩)
  obtain ⟨j,e⟩ := card_pos.mp (show 0 < (X.zone.erase X.pivot).card by
    rw [card_erase_of_mem x.mem];omega)
  obtain ⟨p,z⟩ := mem_erase.mp e
  refine ⟨unitVec K j,?_,?_⟩
  · intro w q
    have a : w ≠ j := by intro u; exact q (u.symm ▸ z)
    simp [unitVec,a]
  intro b
  have u := b _ z
  simp [unitVec,p.symm] at u

theorem visible (z : Coordinates.Visible h B s f P u) (c : Clean h B s) :
    View h B s f P u := by
  obtain ⟨_,_,_,v,y⟩ := z
  refine ⟨c,y.march,?_,fun j n => v.off j (y.march.sub n) (y.rest j n),?_⟩
  · intro X m
    obtain ⟨i,n,rfl⟩ := (y.cover X).mp m
    exact v.source i n
  intro X m
  obtain ⟨i,n,rfl⟩ := (y.cover X).mp m
  obtain ⟨r,p,q⟩ := address c.binary (v.active i n)
  exact ⟨r,p,(v.exact r).mpr ⟨i,n,q⟩⟩

theorem drop (c : Clean h B (X.zone ∪ t)) (x : X.Active h B)
    (p : Cross B X.zone t X.normal (B X.pivot)) (a : X.off f) (b : X.off r)
    (w : hit h B (X.zone ∪ t) f r) : hit h B t f r := by
  rcases p.cases (c.restrict subset_union_left x.whole) (p.clean x c) w with n|n|n|n
  · exact (x.conflict a b n).elim
  · exact n
  · exact (x.conflict x.off_self a n.1).elim
  exact (x.conflict x.off_self b n.1).elim

end Flat

end
end FastLDMI.TS2
