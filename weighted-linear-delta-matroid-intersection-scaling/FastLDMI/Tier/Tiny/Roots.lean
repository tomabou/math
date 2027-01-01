import FastLDMI.Tier.Tiny.Slice

/-! # The partition used to schedule disjoint small-root repairs -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Isle

def area (g : V → V) (h : V) := univ.filter fun i => g i = h

@[simp] theorem mem_area {g : V → V} : i ∈ area g h ↔ g i = h := by simp [area]

abbrev partOf (g : V → V) (h : V) := inside (area g h)

theorem belongs {g : V → V} : partOf g h i ↔ g i = h := mem_area

theorem partOf_closed (g : V → V) (h : V) : Sectional.Closed g (partOf g h) := by
  intro i j e
  rw [belongs,belongs,e]

theorem partOf_trim (g : V → V) (h : V) : PartOf g All (partOf g h) :=
  ⟨fun _ _ => trivial,fun _ _ _ _ e => (partOf_closed g h e).mp⟩

theorem partOf_all (g : V → V) (h : V) :
    partOf g h = region All g h := by
  ext i
  rw [belongs,region,and_iff_right (show All i from trivial)]

structure Roots (m : ℕ) (δ : ℤ) (P Q : Book V K) (Y : Bin V K) (x : Store V K)
    (L : Polar.Change V K) (D J : Finset V) : Prop where
  cache : Cache P Y All x L
  normal : Normal m Y All x
  clear : Clear Y All x δ
  zero : x.B = 0
  increase : Raise P Q D J
  changes : Q = payment P Q.pay
  affected : ∀ h, (J ∩ area x.m h).Nonempty →
    Pocket m P Y (area x.m h) h x L ∧ Tag m D P.mate P.pay (partOf x.m h) h x.q (x.nodes h)

variable {δ : ℤ}
namespace Roots
variable (rows : Roots m δ P Q Y x L D J)
include rows

theorem inside (k : (J ∩ area x.m h).Nonempty) : (D ∩ area x.m h).Nonempty :=
  k.mono (inter_subset_inter_right rows.increase.subset)

theorem untouched (h : V) (w : ¬(J ∩ area x.m h).Nonempty) :
    Slice m δ Q Y (partOf x.m h) x x L L 1 := by
  have t := partOf_trim x.m h
  refine Slice.same ?_ ?_ (rows.clear.trim t) ?_
  · have eq : ∀ i, partOf x.m h i → P.pay i = Q.pay i := by
      intro i u
      have b : i ∉ J := fun a => w ⟨i,mem_inter.mpr ⟨a,u⟩⟩
      rw [rows.increase.price,if_neg b,add_zero]
    have a := Payment.cache (P:=P) (o:=P.pay) (rows.cache.trim t) eq
    rwa [← rows.changes] at a
  · intro i p
    rw [t.region_eq p]
    exact rows.normal i trivial
  intro i j _ _; rw [rows.zero]; rfl

end Roots

end
end FastLDMI.Tier.Tiny
