import NR53.PackResult
import NR53.RivalTie
import NR53.TierTrace
import NR53.Ties

/-! Only the two endpoint masks matter. The private pairs are accounted for
by deleted units, and invisible owners by a single bound on their number.
The sets may be chosen independently for each call. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff

section
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
open Ordinary Rack Loom
variable {e t : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {D : Prices r e}
  {R V : Selection p} {I₀ I₁ I₂ : Selection r} {x : Loom F} {y : Answer}

theorem owner_bound {G : Finset P} (name : Fin p → P)
    (invis : ∀ j ∉ E, j ∉ V → name j ∈ G) :
    ((J ∆ K).image name).card ≤ mismatch J K E + mismatch J K V + G.card := by
  let f := fun T : Selection p => ((J ∩ T) ∆ (K ∩ T)).image name
  have s : (J ∆ K).image name ⊆ f E ∪ f V ∪ G := by
    intro i g
    obtain ⟨j,h,rfl⟩ := mem_image.mp g
    have d (T : Selection p) (v : j ∈ T) : name j ∈ f T := by
      apply mem_image_of_mem
      simpa only [mem_symmDiff,mem_inter,v,and_true] using h
    by_cases a : j ∈ E
    · exact mem_union_left _ (mem_union_left _ (d E a))
    by_cases b : j ∈ V
    · exact mem_union_left _ (mem_union_right _ (d V b))
    exact mem_union_right _ (invis j a b)
  have l (T : Selection p) : (f T).card ≤ mismatch J K T := by
    exact card_image_le.trans (card_diff (J ∩ T) (K ∩ T)).le
  exact (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add (l E) (l V))) _))

def Radius (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (J : Selection p) (I₀ : Selection r) (x : Loom F) (E : Selection p) (B : ℕ) :=
  ∀ K T, Tight A w D J I₀ K T →
    x.Nearby T.card (4*(mismatch J K E+(I₀.card-T.card)+4*B))

theorem radius_of_owners {G : Finset P} {name : Fin p → P}
    (h : ∀ K T, Tight A w D J I₀ K T →
      x.Nearby T.card (4*((J ∆ K).image name).card))
    (invis : ∀ j ∉ E, j ∉ V → name j ∈ G) (b : G.card ≤ 4*B)
    (private_bound : ∀ K T, Tight A w D J I₀ K T → mismatch J K V ≤ I₀.card-T.card) :
    Radius A w D J I₀ x E B := by
  intro K T e
  obtain ⟨Y,f,a,l⟩ := h K T e
  refine ⟨_,f,a,l.trans (Nat.mul_le_mul_left _ ((owner_bound name invis).trans ?_))⟩
  exact Nat.add_le_add (Nat.add_le_add_left (private_bound K T e) _) b

/-! An observation-free interval is compared against its actual endpoint.
At a crossing either a whole budget of units is deleted or the remaining
gap to that endpoint at least halves. -/
theorem big_or_half {g d : ℕ} (p : 0 < B)
    (h : g*(32*B) ≤ d*(4*(6*B+(g+d)))) : B ≤ d ∨ g ≤ d := by
  by_contra! f
  have l := Nat.mul_lt_mul_of_pos_right f.2 p
  have r := Nat.mul_le_mul_right g f.1.le
  have q := Nat.mul_le_mul_right d f.1.le
  nlinarith only [h,l,r,q]

theorem Radius.progress (rad : Radius A w D J I₀ x E B)
    (v : x.Competitive L y) (a : x.s = I₀.card) (b : (x.left y).card = I₁.card)
    (h : Tight A w D J I₀ R I₂) (t : I₂ ⊆ I₁)
    (p : mismatch J Z E < B) (z : mismatch R Z E < B)
    (l : 32*B ≤ L) (c : L ≤ x.length y) :
    I₁.card < I₀.card ∧
      (B ≤ I₀.card-I₁.card ∨ 2*(I₁.card-I₂.card) ≤ I₀.card-I₂.card) := by
  have r := v.1.volume
  rw [a,b] at r
  have m : I₁.card < I₀.card := by
    by_contra! f
    rw [v.1.unchanged (by omega),length,
      show x.set x.start = givenPairs x.p x.k from given_mask x.tray,distance_self] at c
    omega
  have d := card_le_card t
  have u := (v.compare (rad _ _ h) (by omega)).1
  rw [a,b] at u
  have e := triangle J R Z E
  have q := big_or_half (B:=B) (g:=I₁.card-I₂.card) (d:=I₀.card-I₁.card)
    (by omega) ((Nat.mul_le_mul_left _ (l.trans c)).trans
      (u.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))))
  omega

theorem Radius.overshoot (rad : Radius A w D J I₀ x E B)
    (v : x.Competitive L y) (h : Tight A w D J I₀ K I₁)
    (b : (x.left y).card = I₁.card) (p : mismatch J Z E < B) (l : 32*B ≤ L) :
    exceed (4*L) (x.length y) ≤
      16*((I₀.card-I₁.card) + marks Z (repair K Z E B)) := by
  have w := (v.compare (rad _ _ h) b.ge).2
  have e := triangle J K Z E
  rw [pay]
  unfold exceed
  split_ifs <;> omega

end

/-! An upper or middle call at a fixed numerical price. Its endpoints are
weighted bases, and both its length and its bill refer to invoke. -/
section
variable {r p u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p}
open Ordinary Rack Loom
variable {e t : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {D : Prices r e}
  {R V : Selection p} {I₀ I₁ I₂ : Selection r} {x : Loom F} {y : Answer}
variable [DecidableEq F] {a : Request F} {l : List (Request F)}

structure Leg (k u t : ℕ) (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (Z E J : Selection p) (I₀ : Selection r) (K : Selection p) (I₁ : Selection r)
    (a : Request F) : Prop where
  same : a.2 = (u,t,false)
  active : u^5 ≤ t
  start : a.1.s = I₀.card
  cap : I₀.card ≤ t
  rows : 0 < a.1.r
  small : mismatch J Z E < u^8
  radii : Radius A w D J I₀ a.1 E (u^8)
  out : Tight A w D J I₀ K I₁
  finish : left k a = I₁.card

namespace Leg
variable (h : Leg k u t A w D Z E J I₀ K I₁ a)
include h

theorem run : a.1.Competitive (k*u^8) (invoke k a) := by
  simp only [invoke,h.same,Bool.false_eq_true,ite_false,not_lt.mpr h.active,cut]
  split
  · exact upper_competitive h.rows _
  · exact middle_competitive h.rows _

theorem overshoot (p : 32 ≤ k) :
    exceed (4*(k*u^8)) (a.1.length (invoke k a)) ≤
      16*((I₀.card-I₁.card) + marks Z (repair K Z E (u^8))) :=
  h.radii.overshoot h.run h.out h.finish h.small (Nat.mul_le_mul_right _ p)

theorem progress (p : 32 ≤ k) (c : k*u^8 ≤ a.1.length (invoke k a))
    (v : Tight A w D K I₁ R I₂) (m : mismatch R Z E < u^8) :
    I₁.card < I₀.card ∧
      (u^8 ≤ I₀.card-I₁.card ∨ 2*(I₁.card-I₂.card) ≤ I₀.card-I₂.card) :=
  h.radii.progress h.run h.start h.finish (h.out.trans v) v.sub h.small m
    (Nat.mul_le_mul_right _ p) c

end Leg

end

end NR53.Interval
