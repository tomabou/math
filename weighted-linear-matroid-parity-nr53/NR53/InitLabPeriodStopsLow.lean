import NR53.InitLabPeriodStops

/-! A descent to a child preserves the fence and all frames under its mark. -/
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

theorem Fenced.splitAt (r : Fenced μ σ u L j) :
    ((∀ i ∈ L, μ i = (u i).2.1) ∧ σ j L) ∨
      ((∀ i ∈ L, μ i < (u i).2.1) ∧
       ∀ k, (childAt u L k).Nonempty → Fenced μ σ (Bands.lower u) (childAt u L k) k) := by
  cases r with
  | stop h q => exact .inl ⟨h,q⟩
  | more h q => exact .inr ⟨h,q⟩

theorem slice_eq (h : B.Points u L) (a : B.Inside s j L P) (v : k ∈ centers B.pin L) :
    childAt u L k = B.cell k := by
  ext i
  constructor
  · rintro ⟨m,e⟩
    exact Fin.ext ((h.head i m).symm.trans e)
  intro m
  have p := a.subset k v m
  exact ⟨p,(h.head i p).trans (congrArg Fin.val m)⟩

theorem Fenced.previous (q : Fenced μ σ u L j) (w : μ j < (u j).2.1)
    (y : j ∈ L) (h : B.Points u L) (a : B.Inside s j L P) (v : k ∈ centers B.pin L) :
    Fenced μ σ B.old (B.cell k) k := by
  obtain ⟨_,f⟩ := q.splitAt.resolve_left (fun p => w.ne (p.1 _ y))
  have e := slice_eq h a v
  have g := f k ⟨k,e.symm ▸ (show k ∈ B.cell k from v.2)⟩
  rw [e] at g
  refine g.change ?_
  intro i b
  have c₀ := h.from_old i (a.subset k v b)
  exact Or.inr ⟨c₀.len.symm,c₀.height.symm,fun _ t =>
    (c₀.cells _ (t.trans_eq c₀.height.symm)).symm⟩

theorem Retained.previous (g : Retained c u z L) (h : B.Points u L)
    (a : B.Inside s j L P) (v : k ∈ centers B.pin L)
    (r : Fenced (c.levels n) σ B.old (B.cell k) k) :
    Retained c B.old z (B.cell k) := by
  intro i e m b
  have p := a.subset k v e
  have w : m < (B.old i).2.1 := b.trans_le (r.sealed e)
  exact ((h.from_old i p).cells m w).trans (g i p m b)

end NR53.Branched.Rescan.Period
