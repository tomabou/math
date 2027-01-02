import NR15.Tier.OfParts
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

namespace Schedule
variable (q : Schedule n u k) {c d : Fin k} {i j : Fin (2*k)}
include q


omit q in
def place (k : ℕ) (L : Finset (Fin n)) (a : Fin n) : Bonds.Space n (2*k) :=
  Sum.inl (if a ∈ L then Sum.inl a else Sum.inr a)

omit q in
theorem place_injective (k : ℕ) (L : Finset (Fin n)) : Function.Injective (place k L) := by
  intro i j e
  unfold place at e
  split_ifs at e <;> simp at e <;> exact e

def ExactBefore (w : Fin u.1.2.1) :=
  ∀ x : Fin u.1.2.1, w.val = x.val + 1 → q.band x = q.band w →
    ∀ i : Fin n, mark u w.val i = pivot u w.val → i ∈ field n u x

theorem wide (w : Fin u.1.2.1) (g : q.ExactBefore w) :
    ∃ f : Fin n → Bonds.Space n (2*k),
      Function.Injective f ∧
        (∀ i, color u i = true → f i ∈ Bonds.pad (2*k) (black n u)) ∧
        (∀ i ∈ field n u w, f i ∈ Bonds.lift q.fields (q.index w) (q.fields (q.index w))) ∧
        ∀ i ∈ field n u w, mark u w.val i = chief u w.val ↔
          f i ∈ Bonds.lift q.fields (q.index w) (q.coreAt (q.index w)) := by
  by_cases e : q.base w = w
  · have a : q.index w = lo (q.band w) := ite_eq_left e
    refine ⟨fun i => Sum.inl (Sum.inl i),Sum.inl_injective.comp Sum.inl_injective,?_,?_,?_⟩
    · exact fun i b => inl_mem_disjSum.mpr (inl_mem_disjSum.mpr (in_shade.mpr b))
    · intro i b
      have p := q.marked w b
      exact Bonds.mem_left.mpr (inl_mem_disjSum.mpr p)
    intro i b
    rw [a,q.core_lo,show q.low _ = w from e,Bonds.mem_left,inl_mem_disjSum,in_core]
    exact (and_iff_right (in_field.mp b)).symm
  obtain ⟨x,l,v⟩ := q.predecessor e
  have a : q.index w = hi (q.band w) := ite_eq_right e
  let L := field n u x ∪ shade n u
  have z (i : Fin n) (b : i ∈ field n u w) : i ∈ L ↔ i ∈ field n u x := by
    unfold L
    rw [mem_union]
    exact or_iff_left_of_imp fun h => q.previous_black v b (in_shade.mp h)
  refine ⟨place k L,place_injective _ _,?_,?_,?_⟩
  · intro i b
    have r : i ∈ L := mem_union_right _ (in_shade.mpr b)
    rw [place,ite_eq_left r]
    exact inl_mem_disjSum.mpr (inl_mem_disjSum.mpr (in_shade.mpr b))
  · intro i b
    have p := q.marked w b
    rw [place,Bonds.mem_left]
    split
    · exact inl_mem_disjSum.mpr p
    exact inr_mem_disjSum.mpr p
  intro i b
  rw [q.crown l v,place,Bonds.mem_left,a,q.core_hi]
  split
  · next h =>
      rw [inl_mem_disjSum]
      exact iff_of_true (q.previous_mark l v ((z i b).mp h)) (q.upper w b)
  next h =>
    rw [inr_mem_disjSum]
    have f := mt (z i b).mpr h
    refine iff_of_false (mt (g x l v i) f) (fun p => f ?_)
    rw [←v] at p
    exact q.lower _ p

theorem matching {L : Set (Fin n)} {part : Rescan.Period.Partition n}
    {A : Form F (Fin n → F)} {f : Fin n → ℤ}
    (m : Fold u w.val L a)
    (r : Layout u w.val part) (c : Whole u w.val L)
    (g : q.ExactBefore w) :
    ∃ d, Packing.Match (ports part f A) (part.active L) (color u)
      (q.forest (some (q.index w))) d (chief u w.val) := by
  obtain ⟨d,i,y,v,t⟩ := q.wide w g
  refine ⟨d,i,y,?_,?_,?_⟩
  · exact fun i e => v _ (in_field.mpr ((m.area i).mpr ((r.inside c _).mp e)))
  · intro i e
    change (part.pin i).val = chief u w.val ↔ _
    rw [←r.labels]
    exact t _ (in_field.mpr ((m.area i).mpr ((r.inside c _).mp e)))
  intro j _ e
  obtain ⟨i,_,r₀,z⟩ := q.h.elected (w:=w) (lt_of_eq_of_lt e.symm j.val.isLt)
  exact ⟨i,Subtype.ext (Fin.ext ((r.labels _).symm.trans (z.trans e.symm))),r₀⟩

end Schedule
end Fast
end NR53.Recovery.Mid.Fir
