import FastLDMI.Distance.Frame

/-! # A simultaneous, strictly interior time interval -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor Polar Motion
noncomputable section
variable {T W I K : Type} [DecidableEq W] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] [Field K] [DecidableEq K]
  {B : Tree T W} {S : Chart T I K} {D : MatrixD (Axes T I) W}
  {x : Store (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
  {P : Finset W} {u : W → ℕ} {i j : T} {c : ℤ} {k : ℕ}

def duration (P : Finset W) (k : ℕ) (v : W) := if v ∈ P then k else 0

def progress (axis : Axis (Axes T I)) (B : Tree T W) (S : Chart T I K)
    (x : Store (Axes T I) K) (P : Finset W) (k : ℕ) :=
  advance mate x (Arbor.Code.chosen axis x (movers B S P)) k

def Travels (B : Tree T W) (S : Chart T I K) (D : MatrixD (Axes T I) W)
    (x y : Store (Axes T I) K) (u : W → ℕ) : Prop :=
  (∃ L, Frame (B.shorten u) S (shift B u D) y L) ∧
    ∀ i ∈ S.live, y.q (inl i) = x.q (inl i) - u (B.pos i)

namespace Frame
variable (a : Frame B S D x L) (axis : Axis (Axes T I))
    (clean : ∀ v ∈ P, B.Clean v) (sync : Sync B S x.q P c) (strict : Strict B S x.q P)
include a clean sync strict

theorem interval
    (legal : B.Legal (duration P k)) (safe : ∀ i, Clear B (duration P k) (D i))
    (z : Stride x (Arbor.Code.chosen axis x (movers B S P)) k) :
    Travels B S D x (progress axis B S x P k) (duration P k) := by
  have act := active sync
  have stop := a.stopped clean strict
  have sc := Arbor.Code.scope axis (a.forest.active a.alt act).base stop a.locality a.placed.fixed
  have y := Arbor.Code.change axis a.forest a.alt act stop z
  have reach : ∀ i ∈ movers B S P, ∃ v ∈ B.verts, D i v = 0 ∧ (k : ℤ) ≤ duration P k v := by
    intro i h
    obtain ⟨j,u,rfl⟩ := mem_image.mp h
    obtain ⟨e,g⟩ := mem_filter.mp u
    exact ⟨_,a.shape.placed j,a.grid.live _ e,by simp [duration,g]⟩
  refine ⟨⟨_,a.shape.shorten _,a.alt,a.grid.projected a.shape legal,y.advance,
    y.placed sc (retreat a.shape legal a.grid.label safe reach) a.placed⟩,?_⟩
  intro i h
  by_cases v : B.pos i ∈ P
  · rw [duration,if_pos v]
    exact moving_price (P := plant S) (Arbor.Code.plan axis a.forest a.alt act stop) _
      (mem_image_of_mem inl (mem_filter.mpr ⟨h,v⟩))
  rw [duration,if_neg v,Nat.cast_zero,sub_zero]
  exact Arbor.Scope.frozen (P := plant S) sc (a.other clean h v)

theorem tick (legal : B.Legal (duration P 1)) :
    Travels B S D x (progress axis B S x P 1) (duration P 1) := by
  have y : ∀ i, duration P 1 i ≤ 1 := by intro i; unfold duration; split <;> decide
  have p := Arbor.Code.plan axis a.forest a.alt (active sync) (a.stopped clean strict)
  exact a.interval axis clean sync strict legal (fun i => clear_unit y _) (a.forest.unit_stride p)

end Frame
end
end FastLDMI.Distance
