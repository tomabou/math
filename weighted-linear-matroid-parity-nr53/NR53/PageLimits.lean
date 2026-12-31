import NR53.PageArchive
import NR53.PageWidth

/-! An injection into the accounting tree proves every size bound. Only active axes must be related to the current region and the distinguished heavy child. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {n : ℕ} {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Wedge Wedge.Recover Substitute Substitute.Pool Recovery.Labels
variable {p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
variable {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}
variable {Z : Region} {d : Fin n → Z.I}
structure Match (R : Hubs D H) (S : Set H) (γ : Fin n → Bool) (Z : Region)
    (d : Fin n → Z.I) (key : ℕ) : Prop where
  inj : Function.Injective d
  row : ∀ i, γ i = true → d i ∈ Z.M
  active : ∀ i, R.ofAxis i ∈ S → d i ∈ Z.S Z.x
  heavy : ∀ i, R.ofAxis i ∈ S → ((R.hub (R.ofAxis i)).val = key ↔ d i ∈ Z.Y Z.x)
  main : ∀ k ∈ S, (R.hub k).val = key → ∃ i, R.ofAxis i = k ∧ γ i = true

omit [Field F] in
theorem addresses {Z : Region} {d : Fin n → Z.I}
    (r : Function.Injective d) (s : Finset Z.I) :
    ∃ Y : Finset ℕ, Y.card ≤ s.card ∧ ∀ i : Fin n, d i ∈ s → i.val ∈ Y := by
  classical
  let q := univ.filter (fun i : Fin n => d i ∈ s)
  have e : q.card ≤ s.card := by
    rw [← card_image_of_injective q r]
    exact card_le_card (by intro x t;obtain ⟨j,p,rfl⟩ := mem_image.mp t;exact (mem_filter.mp p).2)
  exact ⟨q.image Fin.val,card_image_le.trans e,
    fun i u => mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩⟩

theorem Match.fits (m : Match R S γ Z d key) (a₀ : Archive R S π γ C) :
    Bound (baseOf n key C) Z := by
  have h := a₀.ready key
  let x := baseOf n key C
  have useAxis (i : ℕ) (b : i < x.n) (l : x.live i = true) :
      R.ofAxis ⟨i,b⟩ ∈ S := (h.live ⟨i,b⟩).mp l
  have candidate (i : Fin n) (l : R.ofAxis i ∈ S) :
      x.owner i.val = x.key ↔ d i ∈ Z.Y Z.x := by
    have w : x.owner i.val = (R.hub (R.ofAxis i)).val := h.owner i
    rw [w];exact m.heavy _ l
  refine ⟨?_,?_,?_,?_⟩
  · have u : n ≤ Fintype.card Z.I := by simpa using Fintype.card_le_of_injective d m.inj
    exact u.trans (Nat.le_succ _)
  · intro i b l c
    have e := (m.heavy _ (useAxis i b l)).mpr ((candidate _ (useAxis i b l)).mp c)
    obtain ⟨j,p,u⟩ := m.main _ (useAxis i b l) e
    exact (h.busy ⟨i,b⟩).mpr ⟨j,p,(a₀.color _ j).trans u⟩
  · obtain ⟨Y,b,q⟩ := addresses m.inj (Recovery.heavy Z.M Z.Y Z.x)
    exact ⟨Y,b,fun i t l r p => q ⟨i,t⟩ (mem_inter.mpr
      ⟨(candidate _ (useAxis i t l)).mp p,m.row _ ((a₀.color key ⟨i,t⟩).symm.trans r)⟩)⟩
  have fr (i : Fin n) (e : R.ofAxis i ∈ S) (w : x.owner i.val ≠ x.key) :
      d i ∈ fringe Z.S Z.Y Z.x :=
    mem_sdiff.mpr ⟨m.active i e,mt (candidate _ e).mpr w⟩
  rintro (_|_)
  · obtain ⟨Y,b,q⟩ := addresses m.inj (fringe Z.S Z.Y Z.x)
    exact ⟨Y,b,fun i t l _ p => q _ (fr _ (useAxis i t l) p)⟩
  obtain ⟨Y,b,q⟩ := addresses m.inj (light Z.M Z.S Z.Y Z.x)
  exact ⟨Y,b,fun i t l r p => q ⟨i,t⟩ (mem_inter.mpr
    ⟨fr _ (useAxis i t l) p,m.row _ ((a₀.color key ⟨i,t⟩).symm.trans r)⟩)⟩

end NR53.Packing
