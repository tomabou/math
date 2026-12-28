import GMP.Correctness
import UMP.Dictionary
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# From exchange determinants and frozen residuals to a table law

The input side of this bridge is an exchange minor in the initial completed
basis. The record side is a square old panel and three border blocks. A
continuation must embed in these blocks using the same old panel. The
Schur complement, its subdivision, the forcing of dedicated predecessors,
and the charge to distinct closed cuts are proved here and in `GMP.Restart`.

The graph-dependent construction of the border blocks and realization of
unblocked pieces are explicit obligations of the frozen representation.
-/

namespace GMP.Certificate

open UMP UMP.Augment UMP.Dictionary Finset Equiv
open scoped symmDiff

variable {F : Type} [Field F] {n m i j k ℓ K cap : ℕ}
variable {A : PairMatrix F n m} {s t u : Selection m} {Z W X : Finset (Fin n)}
variable {hZ : Completed A s Z}

/-- The decoder returns retained singleton columns and a regular exchange in
the *original* fundamental matrix. The two sizes are testable independently. -/
structure Exchange (hZ : Completed A s Z) (t : Selection m) (W : Finset (Fin n))
    (i ℓ : ℕ) : Prop where
  regular : PivotOK hZ t W
  release : (Z \ W).card = 2*i
  rows : (removed s t Z W).card = i*(ℓ+1)

private theorem dist_eq (hc : t.card = s.card + i) :
    distance s t = 2*(s \ t).card + i := by
  have h1 := card_sdiff_add_card_inter s t
  have h2 := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at h2
  unfold distance
  omega

theorem Exchange.complete (h : Exchange hZ t W i ℓ) : Completed A t W :=
  ((pivot_iff hZ).mp h.regular).2

theorem Exchange.subset (h : Exchange hZ t W i ℓ) : W ⊆ Z :=
  ((pivot_iff hZ).mp h.regular).1

/-- A nonzero exchange of the specified size certifies the real output. -/
theorem Exchange.tight (h : Exchange hZ t W i ℓ) : Tight A s t i ℓ := by
  have hrel := h.release
  rw [card_sdiff_of_subset h.subset] at hrel
  have hc : t.card = s.card + i := by
    have := hZ.2
    have := h.complete.2
    have := card_le_card h.subset
    omega
  refine ⟨h.complete.independent, hc, ?_⟩
  have hr := h.rows
  rw [removal_count, h.release, Nat.mul_add, Nat.mul_one] at hr
  rw [dist_eq hc]
  omega

theorem Exchange.of_tight (hZ : Completed A s Z) (hW : Completed A t W)
    (hw : W ⊆ Z) (ht : Tight A s t i ℓ) : Exchange hZ t W i ℓ := by
  have hd : (Z \ W).card = 2*i := by
    rw [card_sdiff_of_subset hw]
    have := hZ.2
    have := hW.2
    have := ht.count
    omega
  refine ⟨(pivot_iff hZ).mpr ⟨hw, hW⟩, hd, ?_⟩
  have he := ht.dist
  rw [dist_eq ht.count] at he
  rw [removal_count, hd, Nat.mul_add, Nat.mul_one]
  omega

/-- A future tight exchange expressed in the initial coordinates. -/
structure Extension (h : Exchange hZ t W i ℓ) (u : Selection m) (X : Finset (Fin n))
    (j : ℕ) : Prop where
  stock : X ⊆ W
  release : (W \ X).card = 2*j
  larger : Exchange hZ u X (i+j) ℓ
  support : s ∆ t ⊆ s ∆ u
  row_subset : removed s t Z W ⊆ removed s u Z X
  column_subset : t \ s ⊆ u \ s

/-- Existence of a regular larger exchange that keeps the old changed
positions, including exactly the same previously released singletons. -/
theorem Exchange.extend (h : Exchange hZ t W i ℓ) (hs : Lower A s ℓ)
    (hu : Tight A t u j ℓ) :
    ∃ X, Extension h u X j := by
  obtain ⟨X, hx, hc, hd⟩ := hu.retain (h.tight.lower hs) h.complete
  have he := (h.tight.append hu hs).2
  have hsub := h.tight.support_subset hu hs
  refine ⟨X, hx, hd, .of_tight hZ hc (hx.trans h.subset) he, hsub, ?_, ?_⟩
  · rintro (p | a) hp
    · rw [removed_real] at hp ⊢
      have hm : p.1.val ∈ s ∆ t := by
        rw [Finset.symmDiff_def]
        exact mem_union_left _ (mem_sdiff.mpr ⟨p.1.property, hp⟩)
      have hmem := hsub hm
      simp only [Finset.symmDiff_def, mem_union, mem_sdiff, p.1.property,
        true_and, not_true_eq_false, and_false, or_false] at hmem
      exact hmem
    · rw [removed_single] at hp ⊢
      exact fun h => hp (hx h)
  · intro p hp
    have hm : p ∈ s ∆ t := by
      rw [Finset.symmDiff_def]
      exact mem_union_right _ hp
    have he' := hsub hm
    rw [Finset.symmDiff_def, mem_union] at he'
    exact he'.resolve_left (fun h => (mem_sdiff.mp hp).2 (mem_sdiff.mp h).1)

/-- There are `i(ℓ+1)` row positions in an i-success block. -/
abbrev Axis (ℓ i : ℕ) := Fin (i * (ℓ+1))

/-- Fixed old panel and charge map. There is one charge slot per record
for S and a single central slot for T. -/
structure Chart (F : Type) [Field F] (ℓ i K : ℕ) where
  old : Matrix (Axis ℓ i) (Axis ℓ i) F
  old_regular : old.det ≠ 0
  cuts : ℕ
  closed : Finset (Fin cuts)
  charge : ↥closed → Fin i × Fin K
  injective : Function.Injective charge

/-- The new positions in one continuation are indexed on both sides in
the same order. The column involution is the transferred record pairing. -/
structure Border (d : Chart F ℓ i K) (j : ℕ) where
  right : Matrix (Axis ℓ i) (Axis ℓ j) F
  below : Matrix (Axis ℓ j) (Axis ℓ i) F
  fresh : Matrix (Axis ℓ j) (Axis ℓ j) F
  full_regular : (Matrix.fromBlocks d.old right below fresh).det ≠ 0
  a : Perm (Axis ℓ j)
  b : Perm (Axis ℓ j)
  row_mate : Function.Involutive a
  column_mate : Function.Involutive b
  column_free : ∀ x, b x ≠ x
  starts : (singles a).card = 2*j
  front : Fin d.cuts → Restart.Position (Axis ℓ j)
  occurs : Fin d.cuts → Restart.Position (Axis ℓ j) → Prop

namespace Border

variable {d : Chart F ℓ i K} (e : Border d j)

/-- The residual is computed from the two cumulative choices. -/
noncomputable def residual := e.fresh - e.below * d.old⁻¹ * e.right

theorem residual_regular : e.residual.det ≠ 0 := by
  let : Invertible d.old := Matrix.invertibleOfIsUnitDet d.old (isUnit_iff_ne_zero.mpr d.old_regular)
  have h := e.full_regular
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at h
  exact right_ne_zero_of_mul h

/-- Local shape and realization facts for a particular embedding. The
predicate `available` refers to the actual list searched by the table. -/
structure Realizes (available : Prop) : Prop where
  predecessor : ∀ c ∈ d.closed, ∀ x, e.occurs c x →
    Relation.ReflTransGen (Restart.Forces e.a e.b e.residual) x (e.front c)
  realize : ∀ σ S, Piece e.a e.b e.residual σ S →
    (∀ c ∈ d.closed, ∀ x, e.occurs c x → Restart.index σ x ∉ S) → available

theorem blocked {available : Prop} (r : e.Realizes available) (h : ¬available) :
    Restart.Blocked e.a e.b e.residual d.closed e.front e.occurs := by
  refine ⟨e.row_mate, e.column_mate, e.column_free, e.residual_regular, r.predecessor, ?_⟩
  intro σ S hp
  by_contra hn
  apply h
  exact r.realize σ S hp (fun c hc x hx hmem => hn ⟨c,hc,x,hx,hmem⟩)

theorem restart {available : Prop} (r : e.Realizes available) (h : ¬available) :
    j ≤ i*K :=
  (e.blocked r h).S5 e.starts d.charge d.injective

end Border

/-- A frozen representation embeds each later extension with the same
old block. The hypotheses are geometric, without a bound on future gains. -/
def Embeds (h : Exchange hZ t W i ℓ) (d : Chart F ℓ i K) (available : Prop) : Prop :=
  ∀ ⦃u X j⦄, 0 < j → Extension h u X j → ∃ e : Border d j, e.Realizes available

theorem Embeds.bound {h : Exchange hZ t W i ℓ} {d : Chart F ℓ i K} {available : Prop}
    (embed : Embeds h d available) (hs : Lower A s ℓ) (miss : ¬available)
    (hu : Tight A t u j ℓ) : j ≤ i*K := by
  by_cases hj : 0 < j
  · obtain ⟨X, hX⟩ := h.extend hs hu
    obtain ⟨e, he⟩ := embed hj hX
    exact e.restart he miss
  · omega

/-- A checked final exchange and a geometric embedding suffice for the
driver's table contract. A full table needs no exhaustion argument. -/
theorem tableLaw {out : Driver.Outcome m} {available : Prop}
    (hs : Lower A s (Driver.dist k))
    (h : Exchange hZ out.chosen W out.entry.wins (Driver.dist k))
    (le : out.entry.wins ≤ cap)
    (full : out.entry.full = true ↔ out.entry.wins = cap)
    (miss : out.entry.wins < cap → ¬available)
    (chart : out.entry.wins < cap → ∃ d : Chart F (Driver.dist k) out.entry.wins K,
      Embeds h d available) : Driver.TableLaw A K cap k s out := by
  have below (hx : out.entry.full = false) : out.entry.wins < cap :=
    lt_of_le_of_ne le (fun he => Bool.false_ne_true (hx.symm.trans (full.mpr he)))
  refine ⟨h.tight, full.mp, below, ?_⟩
  intro hx j u hu
  have hb := below hx
  obtain ⟨d, hd⟩ := chart hb
  exact hd.bound hs (miss hb) hu

end GMP.Certificate
