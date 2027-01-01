import LDMI.Select

/-! Distance table. It is built once per search. Adding a pair of
indices adds two rows and columns obtained from one vector of offsets.
Existing entries are unchanged. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {t : Wood V} {x i j k h b u v g : V} {z : Site V} {J S P : Finset V}
  {ρ : Mat V W}
set_option linter.unusedSectionVars false

def Cache (f : Frame V) (r : State V K W) (ρ : Mat V W) :=
  ∀ i ∈ r.live f, ∀ j ∈ r.live f, ρ i j = r.d.distance i j

theorem Cache.build (r : State V K W) (f : Frame V) : Cache f r r.d.distance :=
  fun _ _ _ _ => rfl

def growCache (ρ : Mat V W) (d : Dual V W) (P : Finset V) (b t : V) : Mat V W :=
  let a := d.offset P
  fun i j => if i = b ∨ i = t then
    (if j = b ∨ j = t then 0 else a j) else
    if j = b ∨ j = t then a i else ρ i j

namespace Wrap
variable (w : Wrap I r J S b x g)
include w
local notation "s" => r.wrap I.f J S b x g
local notation "t0" => I.f.mate b

theorem distance_zero (hi : i = b ∨ i = t0) (hj : j = b ∨ j = t0) :
    (s).d.distance i j = 0 := by
  rw [w.sum_dist]
  apply sum_eq_zero
  intro h hh
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    simp [hi,hj,w.bud_iff hh,w.tip_iff hh]

theorem cache (v0 : Cache I.f r ρ) : Cache I.f s (growCache ρ r.d J b t0) := by
  intro i hi j hj
  rw [w.new_live] at hi hj
  simp only [growCache]
  by_cases u0 : i = b ∨ i = t0
  · rw [if_pos u0]
    split
    · exact (w.distance_zero u0 ‹_›).symm
    have l : j ∈ r.live I.f := by grind
    rw [Dual.symm]
    rcases u0 with e|e
    · rw [e,w.dist_b l]
    rw [e,w.dist_t l]
  have m : i ∈ r.live I.f := by grind
  rw [if_neg u0]
  split
  next n =>
    rcases n with e|e
    · rw [e,w.dist_b m]
    rw [e,w.dist_t m]
  have l : j ∈ r.live I.f := by grind
  exact (v0 _ m _ l).trans (w.dist_old m l).symm
end Wrap

variable [DecidableEq K]

def tightAt (r : State V K W) (ρ : Mat V W) (x y : V) :=
  decide (r.A x y ≠ 0 ∧ r.d.a x + r.d.a y = ρ x y)

def contactAt (r : State V K W) (ρ : Mat V W) (t : Wood V) (x y : V) :=
  decide (x ∈ t.active ∧ y ∈ t.active ∧ t.own x ≠ t.own y ∧ tightAt r ρ x y)

def reachAt (f : Frame V) (r : State V K W) (ρ : Mat V W) (z : Site V)
    (t : Wood V) (x y : V) :=
  decide (x ∈ t.active ∧ y ∈ z.room r f ∧ ¬ t.visited r.d y ∧ tightAt r ρ x y)

theorem Cache.tight (v0 : Cache I.f r ρ) (hi : i ∈ r.live I.f) (hj : j ∈ r.live I.f) :
    tightAt r ρ i j ↔ r.d.Tight r.A i j := by
  simp only [tightAt,decide_eq_true_eq,v0 i hi j hj,Dual.Tight,Edge]

theorem Cache.contact (v0 : Cache I.f r ρ) (f : Forest I r z t) :
    contactAt r ρ t i j ↔ Contact r t i j := by
  simp only [contactAt,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,n,e⟩
    exact ⟨a,b,n,(v0.tight (f.active_live a) (f.active_live b)).mp e⟩
  intro h
  exact ⟨h.left,h.right,h.other,(v0.tight (f.active_live h.left) (f.active_live h.right)).mpr h.edge⟩

theorem Cache.reach (v0 : Cache I.f r ρ) (f : Forest I r z t) :
    reachAt I.f r ρ z t i j ↔ Reach I r z t i j := by
  simp only [reachAt,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,n,e⟩
    exact ⟨a,b,n,(v0.tight (f.active_live a) (f.room_live b)).mp e⟩
  intro h
  exact ⟨h.act,h.room,h.fresh,(v0.tight (f.active_live h.act) (f.room_live h.room)).mpr h.edge⟩

end LDMI
