import NR53.MarkBound
import NR53.StripProgram

/-! Charging the heavy rows against the axes outside the heavy child. Every ordered pair can occur only at its first separating branch. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Contacts
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I]
  {S Y : H → Finset I} {M : Finset I} {x y : H}

section

def heavy (M : Finset I) (Y : H → Finset I) (x : H) := Y x ∩ M
def fringe (S Y : H → Finset I) (x : H) := S x \ Y x
def light (M : Finset I) (S Y : H → Finset I) (x : H) := fringe S Y x ∩ M
def rows (M : Finset I) (S : H → Finset I) (x : H) := S x ∩ M

structure Cuts (S Y : H → Finset I) (M : Finset I) : Prop extends Tree S where
  child : ∀ x, Y x ⊆ S x
  layer : ∀ x y, S y ⊂ S x → S y ⊆ Y x ∨
    (Disjoint (S y) (Y x) ∧ (rows M S y).card * 2 ≤ (rows M S x).card)

namespace Cuts
variable (c : Cuts S Y M)
include c

omit [Fintype H] in
theorem at_first {i j : I} (a : i ∈ heavy M Y x) (b : j ∈ fringe S Y x) :
    first S x i j := by
  have hi := (mem_inter.mp a).1
  obtain ⟨hj,v⟩ := mem_sdiff.mp b
  refine ⟨c.child x hi,hj,fun y t u w => ?_⟩
  rcases c.layer _ _ t with e|⟨d,_⟩
  · exact v (e w)
  · exact disjoint_left.mp d u hi

theorem area :
    ∑ x, (heavy M Y x).card * (fringe S Y x).card ≤ M.card * Fintype.card I := by
  let f := fun x => heavy M Y x ×ˢ fringe S Y x
  have u : (↑(univ : Finset H) : Set H).PairwiseDisjoint f := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro a e p
    obtain ⟨i,j⟩ := mem_product.mp e
    obtain ⟨k,l⟩ := mem_product.mp p
    exact ne (c.toTree.unique _ _ _ _ (c.at_first i j) (c.at_first k l))
  have v : univ.biUnion f ⊆ M ×ˢ (univ : Finset I) := by
    intro a ha
    obtain ⟨x,_,h⟩ := mem_biUnion.mp ha
    exact mem_product.mpr ⟨(mem_inter.mp (mem_product.mp h).1).2,mem_univ _⟩
  have b := card_le_card v
  rw [card_biUnion u,card_product,card_univ] at b
  simpa only [f,card_product] using b

end Cuts

end

/-! A light row pays once per binary size level. The label is a proof device and is never a primitive charged to the machine. -/
section

def tier (M : Finset I) (S : H → Finset I) (x : H) :=
  Nat.log 2 (rows M S x).card

def levels (M : Finset I) (S Y : H → Finset I) (x : H) :=
  (light M S Y x).image (fun i => (i,tier M S x))

namespace Cuts
variable (c : Cuts S Y M)
include c

omit [Fintype H] in
theorem lower {i : I} (a : i ∈ light M S Y x) (b : i ∈ light M S Y y)
    (u : S x ⊂ S y) : tier M S x < tier M S y := by
  have h := mem_inter.mp a
  have k := mem_sdiff.mp (mem_inter.mp b).1
  have v := (mem_sdiff.mp h.1).1
  have p : 0 < (rows M S x).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨v,h.2⟩⟩
  have t := ((c.layer _ _ u).resolve_left (fun g => k.2 (g v))).2
  have d := Nat.log_mono_right (b:=2) t
  rw [Nat.log_mul_base (by decide) p.ne'] at d
  exact d

omit [Fintype H] in
theorem distinct {i : I} (a : i ∈ light M S Y x) (b : i ∈ light M S Y y)
    (u : tier M S x = tier M S y) : x = y := by
  by_contra ne
  rcases c.nested x y i (mem_sdiff.mp (mem_inter.mp a).1).1
      (mem_sdiff.mp (mem_inter.mp b).1).1 with h|h
  · exact (c.lower a b (Finset.ssubset_iff_subset_ne.mpr ⟨h,c.inject.ne ne⟩)).ne u
  · exact (c.lower b a (Finset.ssubset_iff_subset_ne.mpr ⟨h,c.inject.ne (Ne.symm ne)⟩)).ne u.symm

theorem sum_light :
    ∑ x, (light M S Y x).card ≤ M.card*(logFactor M.card + 1) := by
  have u : (↑(univ : Finset H) : Set H).PairwiseDisjoint (levels M S Y) := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro a e v
    obtain ⟨i,h,rfl⟩ := mem_image.mp e
    obtain ⟨j,k,w⟩ := mem_image.mp v
    obtain ⟨rfl,l⟩ := Prod.mk.inj w
    exact ne (c.distinct h k l.symm)
  have v : univ.biUnion (levels M S Y) ⊆ M ×ˢ range (logFactor M.card + 1) := by
    intro a ha
    obtain ⟨x,_,h⟩ := mem_biUnion.mp ha
    obtain ⟨i,e,rfl⟩ := mem_image.mp h
    have r : (rows M S x).card ≤ M.card := card_le_card inter_subset_right
    exact mem_product.mpr ⟨(mem_inter.mp e).2,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) (r.trans (Nat.le_add_right _ 2))))⟩
  have b := card_le_card v
  rw [card_biUnion u,card_product,card_range] at b
  have k (x : H) : (levels M S Y x).card = (light M S Y x).card :=
    card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).1
  simpa only [k] using b

end Cuts

end

/-! Combining the two disjoint counts. At most three general visits in a compressed class still give a single logarithm in the aggregate area. -/
section

def mass (M : Finset I) := M.card+1
def width (I : Type) [Fintype I] := Fintype.card I+1
def area (M : Finset I) (S Y : H → Finset I) (x : H) :=
  (heavy M Y x).card*(fringe S Y x).card + ((light M S Y x).card+1)*width I

theorem width_pos (I : Type) [Fintype I] : 0 < width I := Nat.succ_pos _
omit [Fintype I] [DecidableEq I] in
theorem mass_pos (M : Finset I) : 0 < mass M := Nat.succ_pos _

omit [DecidableEq I] in
theorem ambient (M : Finset I) : mass M ≤ width I := Nat.succ_le_succ M.card_le_univ

theorem Cuts.total (c : Cuts S Y M) (n : Fintype.card H ≤ 12 * mass M) :
    ∑ x, Recovery.area M S Y x ≤ 16 * (mass M * width I) * logFactor (mass M) := by
  have a := c.area
  have l := c.sum_light
  have v : M.card ≤ mass M := Nat.le_succ _
  have u := logFactor_mono v
  have r := logFactor_pos (mass M)
  have q : ∑ x, (light M S Y x).card ≤ mass M * (2*logFactor (mass M)) :=
    l.trans (Nat.mul_le_mul v (by omega))
  have s : Fintype.card H ≤ 12 * mass M * logFactor (mass M) :=
    n.trans (Nat.le_mul_of_pos_right _ r)
  have b : M.card * Fintype.card I ≤ mass M * width I * logFactor (mass M) :=
    (Nat.mul_le_mul v (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ r)
  simp only [Recovery.area,sum_add_distrib,← sum_mul,sum_const,card_univ,smul_eq_mul,mul_one]
  apply le_trans (add_le_add (a.trans b) (Nat.mul_le_mul_right _ (add_le_add q s)))
  nlinarith [Nat.zero_le (mass M*width I*logFactor (mass M))]

end

/-! Subtree budgets. Charged children may skip nodes, but receive disjoint strict subtrees. Terminal work can be paid from the local allowance. -/
section
variable [DecidableEq H] {B : H → ℝ}

def below (S : H → Finset I) (x : H) := univ.filter fun y => S y ⊆ S x
def fund (S : H → Finset I) (B : H → ℝ) (x : H) := ∑ y ∈ below S x, B y

omit [Fintype I] [DecidableEq H] in
@[simp] theorem mem_below : y ∈ below S x ↔ S y ⊆ S x := by simp [below]

omit [Fintype I] [DecidableEq H] in
theorem limit (p : ∀ i, 0 ≤ B i) (x : H) :
    fund S B x ≤ ∑ i, B i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => p i)

omit [Fintype I] [DecidableEq H] in
theorem covers (p : ∀ i, 0 ≤ B i) (x : H) :
    B x ≤ fund S B x :=
  single_le_sum (fun i _ => p i) (mem_below.mpr Subset.rfl)

omit [Fintype I] [DecidableEq H] in
theorem deeper (h : S y ⊂ S x) : (below S y).card < (below S x).card := by
  apply card_lt_card
  refine ⟨fun i v => mem_below.mpr ((mem_below.mp v).trans h.1),fun g => h.2 ?_⟩
  exact mem_below.mp (g (mem_below.mpr Subset.rfl))

variable {L : Type} [Fintype L]

structure Pieces (S : H → Finset I) (x : H) (f : L → Finset H) : Prop where
  inside : ∀ i, f i ⊆ (below S x).erase x
  apart : ∀ i j, i ≠ j → Disjoint (f i) (f j)

omit [Fintype I] in
theorem Pieces.cap {f : L → Finset H} (d : Pieces S x f) (p : ∀ i, 0 ≤ B i) :
    B x + (∑ i, ∑ j ∈ f i, B j) ≤ fund S B x := by
  have b : (↑(univ : Finset L) : Set L).PairwiseDisjoint f :=
    fun i _ j _ h => d.apart i j h
  have a : univ.biUnion f ⊆ (below S x).erase x := by
    intro j h
    obtain ⟨i,_,u⟩ := mem_biUnion.mp h
    exact d.inside i u
  rw [← sum_biUnion b,fund,← add_sum_erase (below S x) B (show x ∈ below S x from mem_below.mpr Subset.rfl)]
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg a (fun i _ _ => p i)) _

omit [Fintype I] in
theorem Pieces.pay {f : L → Finset H} (d : Pieces S x f) (p : ∀ i, 0 ≤ B i)
    {fee add : L → ℝ} {t : ℝ}
    (l : ∀ i, fee i ≤ add i + ∑ j ∈ f i, B j) (b : t + ∑ i, add i ≤ B x) :
    t + ∑ i, fee i ≤ fund S B x := by
  have u := sum_le_sum (s:=univ) (fun i _ => l i)
  rw [sum_add_distrib] at u
  apply (add_le_add_right u t).trans
  rw [← add_assoc]
  exact (add_le_add_left b _).trans (d.cap p)

end

end NR53.Recovery
