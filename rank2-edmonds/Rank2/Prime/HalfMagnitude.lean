import Rank2.Prime.Half

/-! A two-sided factorization of squared edge weights in the bipartite case. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

open scoped Classical

structure HalfMagnitude (W : Cells m K) (r : Fin m → K) : Prop where
  site : ∀ i, r i ≠ 0
  off : ∀ ⦃i j⦄, Far W i j → Positive W i → gap W i j ^ 2 = r i ^ 2
  on : ∀ ⦃i j⦄, Edge W i j → H W i j ^ 2 = (r i * r j) ^ 2

def factors (W : Cells m K) (p q : Fin m → Fin m) (i : Fin m) : K :=
  if Positive W i then gap W i (p i) else H W (q i) i / gap W (q i) (p (q i))

namespace Half
variable (hs : Half W)
include hs

theorem quotient (hg : Naji.Prime (Edge W)) (hl : Lines W) (ha : Angles W)
    (hi : Positive W i) (e : Edge W i k) (f : Edge W j k)
    {p q : Fin m} (hp : Far W i p) (hq : Far W j q) :
    gap W i p ^ 2 / H W i k ^ 2 = gap W j q ^ 2 / H W j k ^ 2 := by
  by_cases h : i = j
  · subst j
    rw [hs.gap_square hg hl ha hp hq]
  · rw [hs.gap_square hg hl ha hp (hs.inside hi ((hs.same f e).mpr hi) h),
      hs.gap_square hg hl ha hq (hs.shared f e (Ne.symm h)),hs.ratio ha e f h]

theorem make_factor (hg : Naji.Prime (Edge W)) (hl : Lines W) (ha : Angles W)
    {p q : Fin m → Fin m} (hp : ∀ i, Far W i (p i)) (hq : ∀ i, Edge W (q i) i)
    (hi : Positive W i) (e : Edge W i j) :
    H W i j ^ 2 = (factors W p q i * factors W p q j) ^ 2 := by
  have hj := hs.apart e hi
  have t := hs.quotient hg hl ha hi e (hq j) (hp i) (hp (q j))
  have hn := hs.on (hp (q j)) ((hs.separated (hq j)).mpr hj)
  have ht := (div_eq_div_iff (pow_ne_zero 2 e) (pow_ne_zero 2 (hq j))).mp t
  rw [factors,factors,ite_eq_left hi,ite_eq_right hj,mul_pow,div_pow,←mul_div_assoc,
    eq_div_iff (pow_ne_zero 2 hn),mul_comm]
  exact ht.symm

theorem magnitude (hg : Naji.Prime (Edge W)) (hw : Standard W) (hl : Lines W) (ha : Angles W)
    {p q : Fin m → Fin m} (hp : ∀ i, Far W i (p i)) (hq : ∀ i, Edge W (q i) i) :
    HalfMagnitude W (factors W p q) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : Positive W i
    · rw [factors,ite_eq_left h]
      exact hs.on (hp i) h
    · rw [factors,ite_eq_right h]
      exact div_ne_zero (hq i) (hs.on (hp _) ((hs.separated (hq i)).mpr h))
  · intro i j hn hi
    rw [factors,ite_eq_left hi]
    exact hs.gap_square hg hl ha hn (hp i)
  · intro i j e
    by_cases hi : Positive W i
    · exact hs.make_factor hg hl ha hp hq hi e
    rw [hw.swap j i,neg_sq,mul_comm]
    exact hs.make_factor hg hl ha hp hq (hs.alt e hi) (hw.back e)

theorem factor_exists (hg : Naji.Prime (Edge W)) (hw : Silent W (Support.all m)) :
    ∃ r, HalfMagnitude W r := by
  choose p hp _ using hs.sites hg
  choose q hq using hg.has
  exact ⟨_,hs.magnitude hg hw.standard hw.lines hw.angles hp (fun i => hg.symm (hq i))⟩

end Half

end Rank2.Prime
