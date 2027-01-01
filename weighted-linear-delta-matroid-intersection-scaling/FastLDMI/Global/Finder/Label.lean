import FastLDMI.Global.Finder.Shelf

/-! # Bijection between virtual choices and live selections of arms -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}

namespace Shelf
variable {s : Shelf h K} {i : G} {x y : V} {d e : Finset V}
    {p q : ∀ i, s.Label i}


def idx (u : s.Label i) := u.val.val

theorem group (u : s.Label i) : g (idx u) = i := u.val.property

theorem index_inj : Function.Injective (fun u : s.Label i => idx u) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

def selected (s : Shelf h K) (p : ∀ i, s.Label i) :=
  (univ.image (fun i => idx (p i))).filter (fun x => x ≠ s.slots.hub x)

theorem included (p : ∀ i, s.Label i) :
    idx (p i) ∈ s.selected p ↔ (p i).val ≠ h i := by
  rw [selected,mem_filter,and_iff_right (mem_image_of_mem _ (mem_univ i))]
  change idx (p i) ≠ Port.hub h _ ↔ _
  rw [idx,Port.hub_at h (p i).val]
  exact not_congr Subtype.ext_iff.symm

theorem select_iff (a : g x = i) :
    x ∈ s.selected p ↔ idx (p i) = x ∧ (p i).val ≠ h i := by
  constructor
  · intro m
    obtain ⟨w,_,y⟩ := mem_image.mp (mem_filter.mp m).1
    have e := (group (p w)).symm.trans ((congrArg g y).trans a)
    subst w
    exact ⟨y,(included _).mp (y.symm ▸ m)⟩
  rintro ⟨b,c⟩
  rw [← b]; exact (included _).mpr c

theorem allowed (p : ∀ i, s.Label i) : s.slots.Allowed (s.selected p) := by
  refine ⟨?_,Port.distinct_iff.mpr ⟨?_,?_⟩⟩
  · intro i z
    rw [← ((select_iff (s := s) (p := p) (x := i) rfl).mp z).1]
    exact (s.usable _).mpr (p _).property
  · intro x mx y my e
    have gxy := (Port.hub_eq h).mp e
    exact ((select_iff (p := p) (x := x) rfl).mp mx).1.symm.trans
      ((select_iff (p := p) gxy.symm).mp my).1
  intro x _ t
  exact (mem_filter.mp t).2 (s.valid_slots.fixed x).symm

theorem selected_inj (s : Shelf h K) : Function.Injective s.selected := by
  intro p q m
  funext i
  by_cases v : (p i).val = h i
  · by_cases w : (q i).val = h i
    · exact Subtype.ext (v.trans w.symm)
    have u := (included (i := i) q).mpr w
    rw [← m] at u
    exact ((select_iff (group (q i)) |>.mp u).2 v).elim
  have e := (included (i := i) p).mpr v
  rw [m] at e
  exact index_inj ((select_iff (group (p i)) |>.mp e).1.symm)

theorem selected_blank (s : Shelf h K) :
    s.selected (fun i => (s.valid i).blank) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x u
  exact ((select_iff (x := x) rfl).mp u).2 rfl

theorem has (a : s.slots.Allowed d) : ∃ p, s.selected p = d := by
  have j := (Port.distinct_iff.mp a.2).1
  have v := (Port.distinct_iff.mp a.2).2
  have here (i : G) : ∃ u : s.Label i, ∀ x, g x = i →
      (x ∈ d ↔ idx u = x ∧ u.val ≠ h i) := by
    by_cases hit : ∃ x ∈ d, g x = i
    · obtain ⟨x,t,z⟩ := hit
      let w : Part g i := ⟨x,z⟩
      refine ⟨⟨w,(s.usable w).mp (a.1 t)⟩,fun y e => ?_⟩
      change y ∈ d ↔ x = y ∧ w ≠ h i
      constructor
      · exact fun u => ⟨j t u ((Port.hub_eq h).mpr (z.trans e.symm)),fun b =>
          v x t (by change Port.hub h w.val ∈ d; rw [Port.hub_at,← b]; exact t)⟩
      rintro ⟨rfl,_⟩; exact t
    exact ⟨(s.valid i).blank,fun x y => ⟨fun n => (hit ⟨_,n,y⟩).elim,fun n => (n.2 rfl).elim⟩⟩
  choose p m using here
  exact ⟨p,by ext x; exact (select_iff rfl).trans (m (g x) x rfl).symm⟩

def read (s : Shelf h K) (d : Finset V) : ∀ i, s.Label i := by
  classical
  exact if a : s.slots.Allowed d then (has a).choose else fun i => (s.valid i).blank

theorem read_ok (a : s.slots.Allowed d) : s.selected (s.read d) = d := by
  rw [read,dif_pos a]; exact (has a).choose_spec

end Shelf

end
end FastLDMI.Global.Finder
