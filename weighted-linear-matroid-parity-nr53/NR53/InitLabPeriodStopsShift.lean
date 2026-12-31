import NR53.InitLabPeriodStops

/-! The price change of a protected branch is exactly its change in length. This revalidates both the tagged family and the saved book. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}

theorem Archived.shift (b : Archived c α γ s π z j L p u A)
    (q : Shelf s r g j L P) (w : Past g π r j L)
    (v : ∀ i ∈ L, c.mark i.val = (g i).2.1)
    (e : Retained c g z L) (i : Fin n) (a : i ∈ L) :
    r i = stretch p j ((g j).1 - (u j).1 : ℤ) i := by
  have levels := (b.level _ a).symm.trans (v i a)
  have y : buried i (u i) = buried i (g i) := by
    rw [buried,buried,← levels]
    refine sum_congr rfl ?_
    intro k h
    have t : k < c.mark i.val := (mem_range.mp h).trans_eq (b.level i a).symm
    rw [(b.cells.trans e.symm) i a k t]
  have x := (b.history i a).2.symm.trans (w i a).2
  rw [originalPrice,y,originalPrice,q.size i a,b.tags.shelf.size i a] at x
  by_cases h : i = j
  · simp only [h,adjust,stretch,ite_true] at x ⊢
    omega
  simp only [adjust,stretch,ite_eq_right (Ne.symm h),
    ite_eq_right (show i.val ≠ j.val from fun q => h (Fin.ext q))] at x ⊢
  omega

theorem Archived.adapt (b : Archived c α γ s π z j L p u A)
    (q : Shelf s r g j L P) (w : Past g π r j L)
    (v : ∀ i ∈ L, c.mark i.val = (g i).2.1)
    (e : Retained c g z L) (o : ∀ i, s i % 2 = 1) :
    Archived c α γ s π z j L r g A := by
  let y := fun i => ((g i).1,(u i).2)
  have h (i) (d : i ∈ L) : Pile.Same (y i) (g i) :=
    ⟨rfl,(b.level _ d).symm.trans (v i d),fun k l =>
      b.cells.trans e.symm i d k (l.trans_eq (b.level i d).symm)⟩
  have shift := b.shift q w v e
  have u₀ : Badge α (unchecked F (Fin m) n) s r y j L A := by
    apply b.tags.slide (h':=y) flexible_unchecked o shift (fun _ _ => .inl rfl)
    · intro i l a
      exact ((b.pos i l).ne ((b.level i l).trans ((b.history i l).1.head.mp a)).symm).elim
    intro i l _
    change 0 < (g i).1 ∧ ((g i).1 : ℤ) = _
    refine ⟨Nat.pos_of_ne_zero (fun t => (b.pos i l).ne'
      ((v i l).trans ((w i l).1.head.mp t))),?_⟩
    rw [q.size i l,b.tags.shelf.size i l];ring
  obtain ⟨R,r₀⟩ := b.slot
  refine ⟨b.pos,v,e,w,u₀.move flexible_unchecked o (fun _ _ => rfl) h,⟨R,r₀.adapt ?_⟩⟩
  exact ⟨-((g j).1 - (u j).1 : ℤ),fun i a d => by
    rw [shift i a,stretch,ite_eq_right d.symm];ring⟩

end NR53.Branched.Rescan.Period
