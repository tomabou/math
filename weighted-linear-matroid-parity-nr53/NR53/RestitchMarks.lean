import NR53.RestitchPriority
import NR53.LiningMove

/-! A branch keeps its two order tests for any continuation that preserves its relative order. Saved cells outside the active stack never affect either test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}

open Front.Look
variable {j₀ : Fin n} {ρ : ℕ → Fin n → ℕ} {base : Mem ℕ}

def Respects (X : Set (Fin n)) (r : Fin n → ℕ) (base : Mem ℕ) :=
  ∀ i ∈ X, ∀ j ∈ X, r i < r j → base i.val < base j.val

def Certified (x : Refill.File F) (o : ℕ) (X : Set (Fin n)) (j : Fin n) (q : Fin n → ℤ) :=
  ∀ ρ, Ordering x n ρ → o ≤ x.count → ∀ base, Respects X (ρ o) base →
    ∀ (p : Fin n → ℤ) (h : Fin n → Pile F),
      (∀ i ∈ X, p i = q i) → (∀ i ∈ X, Pile.Same (x.pile n o i) (h i)) →
      ∀ (pivot : Bool) (t : ℕ), Marked base pivot t p h X j

theorem kept_order (g : Ordering x n ρ) (u : o ≤ m) (l : m ≤ x.count)
    (e : ∀ i ∈ X, ∀ k, o ≤ k → k < m → ¬Selected x n k i)
    (v : Respects X (ρ m) base) : Respects X (ρ o) base := by
  induction u with
  | refl => exact v
  | @step k a ih =>
    refine ih (Nat.le_of_succ_le l) (fun i b z r t => e i b z r (by omega)) ?_
    intro i b j c h
    exact v _ b _ c (g.same k l i j (iff_of_false
      (fun s => e i b k a (Nat.lt_succ_self _) s.1)
      (fun s => e j c k a (Nat.lt_succ_self _) s.1)) h)

theorem Certified.change {t : Fin n → ℤ} (u : Certified x o X j q)
    (l : o ≤ m) (y : ∀ i ∈ X, t i = q i)
    (g : ∀ i ∈ X, x.cell i.val m = x.cell i.val o)
    (e : ∀ i ∈ X, ∀ k, o ≤ k → k < m → ¬Selected x n k i) :
    Certified x m X j t := by
  intro ρ v c base r₀ p h a b
  apply u ρ v (l.trans c) base (kept_order v l c e r₀) p h
  · exact fun i r => (a i r).trans (y i r)
  intro i r
  have w := b i r
  rwa [File.pile,g i r] at w

theorem width_wide {i : Fin n} (h : i ∈ X) : IndexStack.wide i X ↔ 2 < X.ncard := by
  rw [Set.two_lt_ncard_iff]
  constructor
  · rintro ⟨k,l,u,v,a,b,c⟩
    exact ⟨k,l,i,u,v,h,c,a,b⟩
  rintro ⟨k,l,j,u,v,w,a,b,c⟩
  by_cases e : k = i
  · exact ⟨l,j,v,w,a.symm.trans_eq e,b.symm.trans_eq e,c⟩
  by_cases f : l = i
  · exact ⟨k,j,u,w,e,c.symm.trans_eq f,b⟩
  exact ⟨k,l,u,v,e,f,a⟩

end NR53.Branched.Restitch
