import FastLDMI.Arms.TF.Printed

/-! # Projection through a successful terminal step

The pivot set is D and C agrees off D with the Schur complement of B.
J contains the two final axes and one selected response per transit.
Only vectors, alternating forms and linear equations are used here.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


def Away (D : Finset V) (x : V → K) := ∀ i ∈ D, x i = 0

structure Projected (B C : Matrix V V K) (D : Finset V) (x y : V → K) : Prop where
  change : Supp D (y-x)
  killed : Away D (B *ᵥ y)
  result : ∀ i ∉ D, (B *ᵥ y) i = (C *ᵥ x) i

structure Projection (B C : Matrix V V K) (D : Finset V) (J : Set (V → K)) : Prop where
  before : Alt B
  after : Alt C
  columns : ∀ j ∈ J, Supp D j
  project : ∀ x, Away D x → ∃ y, Projected B C D x y

def Clear (B : Matrix V V K) (J : Set (V → K)) (x : V → K) :=
  ∀ j ∈ J, (B *ᵥ j) ⬝ᵥ x = 0

/-- A nonempty transit packet and its exact response. -/
structure Used (h : V → V) (B : Matrix V V K) (X : Site V K) (s : Finset V) : Prop where
  packet : Packet h X.zone s
  test : ∃ r, KernelTest B s X.normal r

noncomputable def wire (B : Matrix V V K) (X : Site V K) (s : Finset V) :=
  B *ᵥ echo B s X.normal

/-- Characterization of the null directions of the rectangular test.
In a block G the G part of a correction killing J lies in ker f_G.
Its other parts have zero contact with ker f_G. -/
structure Stage (h : V → V) (B : Matrix V V K) (D : Finset V) (J : Set (V → K))
    (X : Site V K) (s : Finset V) (f : V → K) : Prop where
  active : X.Active h B
  clean : Clean h B X.zone
  overlap : s = X.zone ∩ D
  phase : (s = ∅ ∧ f = 0) ∨ (Used h B X s ∧ f = wire B X s)
  source : ∀ j ∈ J, X.off (B *ᵥ j) ∨ B *ᵥ j = f
  separate : ∀ z, Supp D z → Clear B J z → ∃ u,
    Supp s u ∧ X.normal ⬝ᵥ u = 0 ∧ X.off (B *ᵥ (z-u))

/-- The off-pivot restriction of a hyperplane direction. -/
structure Rest (X : Site V K) (D s : Finset V) (f r : V → K) : Prop where
  side : Supp (X.zone \ D) r
  quiet : f ⬝ᵥ r = 0
  lift : ∃ x, X.inside x ∧ Supp s (x-r)

section
omit [DecidableEq V]

theorem zero_dot (a : Supp s x) (b : Away s y) : x ⬝ᵥ y = 0 :=
  (support_dot a (w := 0) b).trans (dotProduct_zero _)

theorem Projection.clear (p : Projection B C D J)
    (m : Projected B C D x y) : Clear B J y := by
  intro j b
  rw [dotProduct_comm,Star.alternate p.before,zero_dot (p.columns _ b) m.killed,neg_zero]

theorem Clear.sub (a : Clear B J x) (b : Clear B J y) : Clear B J (x-y) := by
  intro j k;rw [dotProduct_sub,a j k,b j k,sub_zero]

omit [Fintype V] in
theorem supp_sub (m : Supp s x) (n : Supp s y) : Supp s (x-y) :=
  fun i h => by simp [m i h,n i h]

end

theorem Stage.sub (p : Stage h B D J X s f) : s ⊆ D := p.overlap ▸ inter_subset_right

theorem Stage.in_zone (p : Stage h B D J X s f) : s ⊆ X.zone := p.overlap ▸ inter_subset_left

theorem Stage.away (p : Stage h B D J X s f) : Away s f := by
  rcases p.phase with ⟨_,rfl⟩|⟨u,rfl⟩
  · exact fun _ _ => rfl
  exact ((u.packet.broken p.clean).flat _).1.2

theorem Stage.clear (p : Stage h B D J X s f) (m : X.inside x)
    (u : f ⬝ᵥ x = 0) : Clear B J x := by
  intro j h
  exact (p.source _ h).elim (fun k => k.silent m) (fun k => by rw [k];exact u)

end FastLDMI.Arms.Restore
