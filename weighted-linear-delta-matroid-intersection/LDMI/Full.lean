import LDMI.History

/-! At the end of subdivision every positive cut is closed. Arbitrary
unions of matched pairs then have zero value and a regular submatrix.
This is used both for the pivot and for transporting internal witnesses. -/
open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {c m : V → V} {u : Wide V K W} {x i j k h b : V} {P J L X Y : Finset V}
  {l : V → ℕ} {d : Dual V W} {A : Mat V K}
set_option linter.unusedSectionVars false

def Dual.Evenly (d : Dual V W) (X : Finset V) :=
  ∀ h ∈ d.pos, (X ∩ d.inside h).card % 2 = 0

theorem Dual.Valid.free (a : d.Valid A L) (hk : k ∈ d.cuts) (n : k ∉ d.pos) :
    d.q k = 0 := le_antisymm (not_lt.mp (fun g => n (mem_pos.mpr ⟨hk,g⟩))) (a.pos k hk)

theorem Dual.Valid.tax_pos (a : d.Valid A L) (X : Finset V) :
    d.tax X = ∑ h ∈ d.pos, if (X ∩ d.inside h).card % 2 = 1 then d.q h else 0 := by
  exact (sum_subset d.pos_sub (fun h hh nh => by simp [a.free hh nh])).symm

theorem Dual.Evenly.xor (e : d.Evenly X) (a : d.Valid A L) (Y : Finset V) :
    d.tax (X ∆ Y) = d.tax Y := by
  rw [a.tax_pos,a.tax_pos,show X ∆ Y = Y ∆ X by grind]
  exact sum_congr rfl fun h hh => by rw [parity_inter_xor _ _ _ (e h hh)]

structure Full (I : Problem V K W) (r : State V K W) (P : Finset V) (c : V → V)
    (l : V → ℕ) (u : Wide V K W) : Prop extends Board I r P c (r.d.pos ∩ P) u where
  order : Schedule r.d l
  suffix : ∀ t, Reg u.A (I.f.wide c P (r.d.tail l t ∩ P))

theorem History.full (a : Divided I r P c l u) : Full I r P c l u :=
  ⟨by simpa only [Dual.tail_zero] using a.toBoard,a.order,fun t => a.suffix t (Nat.zero_le _)⟩

namespace Full
variable (a : Full I r P c l u)
include a
local notation "D" => r.d.lifted I.f c u.a
local notation "U" => I.f.wide c P (r.d.pos ∩ P)
local notation "R" => I.f.wide c (r.live I.f) (r.d.pos ∩ P)

theorem closed (hk : k ∈ r.d.pos) : Paired u.m (U ∩ r.d.wing I.f c k) :=
  a.tight.closed (h := k) hk (by
    change (U ∩ r.d.wing I.f c k).card % 2 ≠ 1
    simp only [Ne,a.parity k (r.d.pos_sub hk),mem_inter,hk,true_and]
    tauto)

theorem outside (hk : k ∈ r.d.pos) : Paired u.m (U \ r.d.wing I.f c k) := by
  have h := a.unique.1.toPaired.sdiff (a.closed hk)
  rwa [show U \ (U ∩ r.d.wing I.f c k) = U \ r.d.wing I.f c k by grind] at h

theorem part_even (sub : X ⊆ U) (p : Paired u.m X) : (D).Evenly X := by
  intro h hh
  have g := p.inter (a.closed (k := h) hh)
  rw [show X ∩ (U ∩ r.d.wing I.f c h) = X ∩ r.d.wing I.f c h by grind] at g
  exact g.even

theorem part_reg (sub : X ⊆ U) (p : Paired u.m X) : Reg u.A X :=
  (a.unique.restrict sub p).reg a.alt

theorem zero_edge (hi : i ∈ U) : u.a i + u.a (u.m i) = 0 := by
  refine (a.tight.1.edge hi).2.trans (sum_eq_zero fun k hk => ?_)
  by_cases pos : k ∈ r.d.pos
  · have e : i ∈ r.d.wing I.f c k ↔ u.m i ∈ r.d.wing I.f c k := by
      constructor
      · intro h; exact (mem_inter.mp ((a.closed pos).mem (mem_inter.mpr ⟨hi,h⟩))).2
      · intro h
        have g := (a.closed pos).mem (mem_inter.mpr ⟨a.unique.1.mem hi,h⟩)
        rw [a.unique.1.inv hi] at g
        exact (mem_inter.mp g).2
    exact if_pos e
  simp [Dual.lifted,a.old.valid.free hk pos]

theorem part_value (sub : X ⊆ U) (p : Paired u.m X) : (D).value X = 0 :=
  p.sum_zero fun _ hi => a.zero_edge (sub hi)

theorem evenly : (D).Evenly U := a.part_even (Subset.refl _) a.unique.1.toPaired
theorem value : (D).value U = 0 := a.part_value (Subset.refl _) a.unique.1.toPaired

theorem fixed_paid (sub : X ⊆ r.live I.f) (p : r.d.Paid r.A X) : (D).Paid u.A X := by
  refine ⟨p.1.congr (fun _ hi _ hj => a.fixed _ (sub hi) _ (sub hj)),?_⟩
  have val : (D).value X = r.d.value X :=
    sum_congr rfl fun _ hi => a.price _ (sub hi)
  rw [val,p.2]
  exact sum_congr rfl fun _ _ => by simp only [Dual.lifted,a.old.inter_wing sub]

theorem mixed (hk : k ∈ r.d.pos) (sub : X ⊆ r.live I.f) (hx : X ⊆ r.d.inside k)
    (p : r.d.Paid r.A X) : (D).Paid u.A (X ∪ (U \ r.d.wing I.f c k)) := by
  let H := r.d.wing I.f c k
  let Z := U \ H
  have hz : Z ⊆ U := sdiff_subset
  have xi : X ⊆ H := fun _ hi => (a.old.wing (sub hi)).mpr (hx hi)
  have dis : Disjoint Z X := by unfold Z; grind
  have leg : X ∪ Z ⊆ R := union_subset (sub.trans (I.f.sub_wide ..)) (hz.trans a.large)
  have px := a.fixed_paid sub p
  have pz := a.outside hk
  have val : (D).value (X ∪ Z) = (D).value X := by
    unfold Dual.value; rw [sum_union dis.symm,show ∑ i ∈ Z, (D).a i = 0 from a.part_value hz pz,
      add_zero]
  have tax : (D).tax (X ∪ Z) = (D).tax X := by
    rw [union_comm,← xor_union dis]; exact (a.part_even hz pz).xor a.valid _
  have eq := val.trans (px.2.trans tax.symm)
  refine ⟨(reg_separated a.alt dis.symm ?_).mpr ⟨px.1,a.part_reg hz pz⟩,eq⟩
  intro m hm i hi
  have join := (a.valid.eq_iff leg hm).mp eq
  have set : (X ∪ Z) ∩ (D).inside k = X := by change (X ∪ Z) ∩ H = X; unfold Z; grind
  have cut := join.closed (h := k) hk (by rw [set,px.1.even a.alt]; decide)
  rw [set] at cut
  exact cut.mem hi
end Full

end LDMI
