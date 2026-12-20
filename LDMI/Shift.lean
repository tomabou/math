import LDMI.Prefixes

/-! The large principal pivot, deletion of obsolete coordinates and
renaming. The new support, values and tax are all related to the
same symmetric difference on the extended coordinate set. -/
open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {c : V → V} {u : Wide V K W} {x i j k h b : V} {P J L X Y : Finset V}
  {l : V → ℕ} {B : Mat V K}
set_option linter.unusedSectionVars false

def State.shift (r : State V K W) (f : Frame V) (c : V → V) (P : Finset V)
    (u : Wide V K W) (B : Mat V K) : State V K W :=
  let J := r.d.pos ∩ P
  let t := f.turn c J
  { F := r.F ∆ (P ∩ f.real)
    S := r.S \ P
    d := { r.d.trim f r.d.pos with a := fun i => change (f.wide c P J) u.a (t i) }
    A := fun i j => B (t i) (t j) }

structure Shift (I : Problem V K W) (r : State V K W) (P : Finset V) (c : V → V)
    (l : V → ℕ) (u : Wide V K W) (B : Mat V K) : Prop extends Full I r P c l u where
  finalAlt : Alt B
  ppt : Pivot u.A (I.f.wide c P (r.d.pos ∩ P)) B

theorem Full.shift [DecidableEq K] (a : Full I r P c l u) (w : Sweep V) (base : V) :
    Shift I r P c l u (w.ppt base u.A (I.f.wide c P (r.d.pos ∩ P))) :=
  ⟨a,(w.ppt_correct base a.alt a.reg).1,(w.ppt_correct base a.alt a.reg).2⟩

theorem Dual.tax_two (d : Dual V W) (n : i ≠ j) : d.tax {i,j} = d.distance i j := by
  refine sum_congr rfl fun k _ => ?_
  rw [parity_insert (show i ∉ ({j} : Finset V) by simp [n])]
  by_cases a : i ∈ d.inside k <;> by_cases g : j ∈ d.inside k <;>
    simp [a,g]

namespace Shift
variable (a : Shift I r P c l u B)
include a
local notation "D" => r.d.lifted I.f c u.a
local notation "U" => I.f.wide c P (r.d.pos ∩ P)
local notation "R" => I.f.wide c (r.live I.f) (r.d.pos ∩ P)
local notation "C" => I.f.turn c (r.d.pos ∩ P)
local notation "s" => r.shift I.f c P u B

theorem new_alt : Alt (s).A :=
  ⟨fun i => a.finalAlt.diag (C i),fun i j => a.finalAlt.skew (C i) (C j)⟩

theorem lam : Lam I.f (s).d := by
  have h := a.old.lam.trim r.d.pos_sub
  exact ⟨h.ok,h.bank,h.out,h.paired,h.sub,h.hit,h.nest⟩

theorem schedule : Schedule (s).d l :=
  ⟨a.order.inj,a.order.bound,fun _ hi _ hj e =>
    a.order.lt _ (r.d.pos_sub hi) _ (r.d.pos_sub hj) (mem_sdiff.mp e).1⟩

theorem live : (s).live I.f ⊆ r.live I.f :=
  union_subset_union (I.f.core_mono r.d.pos_sub) sdiff_subset

theorem real_live : I.f.real ⊆ (s).live I.f := subset_union_left.trans subset_union_left
theorem aux_live : I.f.aux r.d.pos ⊆ (s).live I.f := subset_union_right.trans subset_union_left

theorem retained (hi : i ∈ (s).live I.f) : i ∉ I.f.aux (r.d.cuts \ r.d.pos) := by
  have q : i ∈ I.f.live r.d.pos r.S :=
    (union_subset_union (Subset.refl _) sdiff_subset) hi
  rw [a.old.lam.live_trim r.d.pos_sub a.old.req] at q
  exact (mem_sdiff.mp q).2

theorem inside (hi : i ∈ (s).live I.f) :
    i ∈ (s).d.inside h ↔ i ∈ r.d.inside h :=
  mem_sdiff.trans (and_iff_left (a.retained hi))

theorem switched (hi : i ∈ (s).live I.f) :
    C i ∈ r.d.wing I.f c h ↔ i ∈ (s).d.inside h := by
  rw [Dual.mem_wing,a.mir.unturn (a.old.space (a.live hi)) a.bank,a.inside hi]

theorem subs (hx : X ⊆ (s).live I.f) : X.image C ⊆ R := by
  rw [a.mir.turn_image ((hx.trans a.live).trans a.old.space) a.bank]
  exact union_subset_union ((sdiff_subset.trans hx).trans a.live) (image_mono c inter_subset_right)

theorem inter (hx : X ⊆ (s).live I.f) (h : V) :
    (X ∩ (s).d.inside h).image C = X.image C ∩ r.d.wing I.f c h := by
  ext i
  constructor
  · intro e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    obtain ⟨q,p⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨mem_image_of_mem _ q,(a.switched (hx q)).mpr p⟩
  · intro e
    obtain ⟨g,t⟩ := mem_inter.mp e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp g
    exact mem_image_of_mem _ (mem_inter.mpr ⟨hj,(a.switched (hx hj)).mp t⟩)

theorem reg_iff (X : Finset V) :
    Reg (s).A X ↔ Reg u.A (U ∆ X.image C) := by
  rw [← a.ppt.reg a.alt a.finalAlt]
  exact (reg_image (a.mir.turn_inv _).injective (fun _ _ _ _ => rfl)).symm

theorem initial_segments (n : ℕ) : Reg (s).A (I.f.aux ((s).d.pref l n)) :=
  (a.reg_iff _).mpr (a.prefix_reg n)

theorem value_eq (X : Finset V) :
    (s).d.value X = (D).value (U ∆ X.image C) := by
  have e := sum_change U (X.image C) u.a
  rw [sum_image (a.mir.turn_inv _).injective.injOn,
    show ∑ i ∈ U, u.a i = 0 from a.value,sub_zero] at e
  exact e

theorem tax_eq (hx : X ⊆ (s).live I.f) :
    (s).d.tax X = (D).tax (U ∆ X.image C) := by
  rw [a.evenly.xor a.valid,a.valid.tax_pos]
  refine sum_congr rfl fun k _ => ?_
  have e := card_image_of_injective (X ∩ (s).d.inside k) (a.mir.turn_inv (r.d.pos ∩ P)).injective
  rw [a.inter hx] at e
  rw [← e]
  rfl

theorem paid_iff (hx : X ⊆ (s).live I.f) :
    (s).d.Paid (s).A X ↔ (D).Paid u.A (U ∆ X.image C) := by
  rw [Dual.Paid,Dual.Paid,a.reg_iff,a.value_eq,a.tax_eq hx]

theorem new_valid : (s).d.Valid (s).A ((s).live I.f) := by
  refine ⟨fun _ hk => a.old.valid.pos _ (r.d.pos_sub hk),?_⟩
  intro i hi j hj e
  have h := a.new_alt.ne e
  have hx : ({i,j} : Finset V) ⊆ (s).live I.f := by grind
  have sub : U ∆ ({i,j} : Finset V).image C ⊆ R := by
    have := a.large
    have := a.subs hx
    grind
  have bound := a.valid.reg_bound a.alt sub ((a.reg_iff _).mp ((reg_two a.new_alt).mpr e))
  rw [← a.value_eq,← a.tax_eq hx,Dual.tax_two _ h] at bound
  simpa [Dual.value,h] using bound

end Shift

end LDMI
