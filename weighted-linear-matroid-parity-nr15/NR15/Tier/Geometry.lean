import NR15.Tier.Degree
import Mathlib.Data.Fintype.EquivFin

/-!
First-cost ties use a common multiset of two selections. Orient edges
at one varying bit of z. Every other part is now a coordinate fiber.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence
open Finset
variable {C E I : Type}

structure Geometry (edges : C → Finset E) (I : Type) where
  block : C → Set I
  sep : ∀ c d, c ≠ d → Disjoint (block c) (block d)
  pat : E → Bool → I → Bool
  owner : C → E → Bool
  uniq : ∀ e f a b, pat e a = pat f b → e = f
  total : ∀ e f i, (pat e false i).toNat + (pat e true i).toNat =
    (pat f false i).toNat + (pat f true i).toNat
  agree : ∀ c, ∀ e ∈ edges c, ∀ f ∈ edges c, ∀ i, i ∉ block c →
    pat e (owner c e) i = pat f (owner c f) i
  live : ∀ c, 2 ≤ (edges c).card

namespace Geometry
variable {edges : C → Finset E} (g : Geometry edges I)

def bit (c : C) (e : E) (i : I) := g.pat e (g.owner c e) i

theorem alt_total (e f : E) (a b : Bool) (i : I) :
    (g.pat e a i).toNat + (g.pat e (!a) i).toNat =
      (g.pat f b i).toNat + (g.pat f (!b) i).toNat := by
  have := g.total e f i
  cases a <;> cases b <;> simp only [Bool.not_true, Bool.not_false] <;> omega

theorem anchor_exists (c : C) :
    ∃ i ∈ g.block c, (∀ e, g.pat e true i = !(g.pat e false i)) ∧
      ∃ e ∈ edges c, ∃ f ∈ edges c, g.bit c e i ≠ g.bit c f i := by
  obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp (g.live c)
  have d : g.bit c e ≠ g.bit c f := fun eq => ne (g.uniq _ _ _ _ eq)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp d
  refine ⟨i, by by_contra n; exact hi (g.agree c e he f hf i n), ?_, e,he,f,hf,hi⟩
  intro x
  have a := g.alt_total e x (g.owner c e) false i
  have b := g.alt_total f x (g.owner c f) false i
  change (g.bit c e i).toNat + _ = (g.pat x false i).toNat + (g.pat x true i).toNat at a
  change (g.bit c f i).toNat + _ = (g.pat x false i).toNat + (g.pat x true i).toNat at b
  cases p : g.bit c e i <;> cases q : g.bit c f i <;>
    cases r : g.pat x false i <;> cases s : g.pat x true i <;>
    simp [p,q,r,s] at hi a b ⊢
  all_goals
    cases v : g.pat e (!(g.owner c e)) i <;> cases u : g.pat f (!(g.owner c f)) i <;>
      simp_all

def anchor (c : C) : I := (g.anchor_exists c).choose

theorem inside (c : C) : g.anchor c ∈ g.block c :=
  (g.anchor_exists c).choose_spec.1

theorem changes (c : C) (e : E) :
    g.pat e true (g.anchor c) = !(g.pat e false (g.anchor c)) :=
  (g.anchor_exists c).choose_spec.2.1 e

theorem varies (c : C) :
    ∃ e ∈ edges c, ∃ f ∈ edges c,
      g.bit c e (g.anchor c) ≠ g.bit c f (g.anchor c) :=
  (g.anchor_exists c).choose_spec.2.2

def side (z : C) (e : E) := g.pat e false (g.anchor z)

def norm (z : C) (e : E) : I → Bool := g.pat e (g.side z e)

def flip (z c : C) (e : E) := g.bit c e (g.anchor z)

theorem flip_eq (z c : C) (e : E) : g.flip z c e = (g.side z e ^^ g.owner c e) := by
  unfold flip bit side
  cases g.owner c e <;> simp [g.changes]

theorem norm_inj (z : C) : Function.Injective (g.norm z) :=
  fun e f h => g.uniq e f _ _ h

theorem norm_bit (z c : C) (e : E) (i : I) :
    g.norm z e i =
      if g.flip z c e then g.pat e (!(g.owner c e)) i else g.bit c e i := by
  rw [g.flip_eq]
  unfold norm bit
  cases g.side z e <;> cases g.owner c e <;> rfl

theorem norm_same {c : C} {e f : E} (z : C) (he : e ∈ edges c) (hf : f ∈ edges c)
    (t : g.flip z c e = g.flip z c f) (i : I) (hi : i ∉ g.block c) :
    g.norm z e i = g.norm z f i := by
  have d := g.agree c e he f hf i hi
  rw [g.norm_bit z c, g.norm_bit z c, t]
  split
  · have a := g.alt_total e f (g.owner c e) (g.owner c f) i
    rw [d] at a
    have l := Nat.add_left_cancel a
    cases p : g.pat e (!(g.owner c e)) i <;> cases q : g.pat f (!(g.owner c f)) i <;>
      simp_all
  · exact d

theorem norm_out {z c : C} (n : c ≠ z) {e f : E}
    (he : e ∈ edges c) (hf : f ∈ edges c) (i : I) (hi : i ∉ g.block c) :
    g.norm z e i = g.norm z f i :=
  g.norm_same z he hf
    (g.agree c e he f hf (g.anchor z)
      (Set.disjoint_left.mp (g.sep z c (Ne.symm n)) (g.inside z))) i hi

def pattern (z c : C) (e : E) : I → Prop :=
  fun i => i ∈ g.block c ∧ g.norm z e i = true

theorem separation : Separates edges g.pattern := by
  constructor
  · intro z c n e he f hf eq
    apply g.norm_inj z
    ext i
    by_cases hi : i ∈ g.block c
    · have a := congrFun eq i
      simpa [pattern, hi] using a
    · exact g.norm_out n he hf i hi
  · intro z c n b _ m e he f hf
    ext i
    by_cases hi : i ∈ g.block b
    · have t := g.norm_out n he hf i (Set.disjoint_left.mp (g.sep b c m) hi)
      simp [pattern, t]
    · simp [pattern, hi]

variable [Fintype C] [Fintype E] [DecidableEq E] [Nonempty E]

include g in
theorem small (more : ∀ e, 2 ≤ (incident edges e).card) (h : Fintype.card C ≤ 2) :
    Fintype.card E ≤ 2 := by
  have all (c : C) (e : E) : e ∈ edges c := by
    have eq : incident edges e = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simpa using h.trans (more e))
    have m : c ∈ incident edges e := by simp [eq]
    exact (mem_filter.mp m).2
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨z,_,c,_,n⟩ := one_lt_card.mp (more e)
  have inj : Function.Injective (g.flip z z) := by
    intro e f ef
    apply g.norm_inj z
    ext i
    by_cases hi : i ∈ g.block z
    · exact g.norm_out (Ne.symm n) (all c e) (all c f) i
        (Set.disjoint_left.mp (g.sep z c n) hi)
    · exact g.norm_same z (all z e) (all z f) ef i hi
  simpa using Fintype.card_le_of_injective _ inj

variable [DecidableEq C] [Nonempty C]

include g in
theorem cycle (more : ∀ e, 2 ≤ (incident edges e).card) : Cycle edges :=
  g.separation.cycle g.live more (g.small more)

end Geometry
end NR15.Tier.Incidence
