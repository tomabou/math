import FastLDMI.Distance.Rate

/-! # Starting, continuing and finishing an interval at a valid numerical state -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor Polar
noncomputable section
variable {T W I V K : Type} [DecidableEq W] [DecidableEq T] [DecidableEq I] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {x y : Store (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
  {P : Finset W} {u v : W → ℕ} {k : ℕ}

structure SetUp (B : Tree T W) (S : Chart T I K) (D : MatrixD (Axes T I) W)
    (x : Store (Axes T I) K) : Prop where
  ready : ∃ L, Frame (twice B) S D x L
  price : Matched S x.q

omit [DecidableEq T] [DecidableEq W] in
theorem no_change (B : Tree T W) : B.shorten 0 = B := by simp [Tree.shorten]

omit [DecidableEq W] in
theorem still {d : W → ℕ} (p : Label B d) (i : W) (a : i ∈ B.verts) :
    project B 0 d i = d i := by
  apply le_antisymm
  · exact le_trans (project_direct _ _ a) (Nat.sub_le ..)
  obtain ⟨j,b,t⟩ := project_eq 0 d i (B := B) ⟨i,a⟩
  rw [t,no_change,Pi.zero_apply,Nat.sub_zero]
  exact p.upper a b

omit [DecidableEq W] in
theorem Frame.congr (p : Frame B S D x L) (e : ∀ i j, j ∈ B.verts → E i j = D i j) :
    Frame B S E x L := by
  have b : sites B E = sites B D := funext fun i => same_iff.mpr (e i)
  refine ⟨p.shape,p.alt,⟨fun i => ⟨?_,?_⟩,?_⟩,p.forest,by rw [b]; exact p.placed⟩
  · intro v h w k; rw [e _ _ h,e _ _ k]; exact (p.grid.label i).upper h k
  · intro v h w k; rw [e _ _ h,e _ _ k]; exact (p.grid.label i).lower h k
  intro i h; rw [e _ _ (p.shape.placed i),p.grid.live _ h]

omit [DecidableEq W] in
theorem Frame.reprice (p : Frame B S D x L) (δ : T → ℤ) :
    Frame B (S.priceUp δ) D x L :=
  ⟨p.shape,p.alt,p.grid,p.forest,p.placed⟩

namespace SetUp
variable (a : SetUp B S D x)
include a

omit [DecidableEq W] in
theorem shape : B.Shape := by
  obtain ⟨_,p⟩ := a.ready
  have t := p.shape
  exact ⟨t.size,t.src_mem,t.dst_mem,t.placed,t.colored,t.cuts,t.route⟩

omit [DecidableEq W] in
theorem start : Travels (twice B) S D x x 0 := by
  obtain ⟨L,p⟩ := a.ready
  refine ⟨⟨L,?_⟩,fun i _ => by simp⟩
  rw [no_change]
  exact p.congr (fun i => still (p.grid.label i))

omit [DecidableEq W] in
theorem ahead (h : Travels (twice B) S D x y u) : Ahead B S y.q u := by
  intro i v; rw [h.2 _ v,a.price _ v]; rfl

omit [DecidableEq W] in
theorem finish (h : Travels (twice B) S D x y (double u)) :
    SetUp (B.shorten u) (S.priceUp (B.prices u)) (shift (twice B) (double u) D) y := by
  refine ⟨?_,(a.ahead h).matched rfl⟩
  obtain ⟨M,b⟩ := h.1
  rw [twice_shorten] at b
  exact ⟨M,b.reprice _⟩

variable [Fintype T] [Fintype I] [DecidableEq K]

theorem tick (axis : Axis (Axes T I)) (h : Travels (twice B) S D x y u)
    (l : (twice B).Legal (u + duration P 1)) (sync : ∀ i ∈ P, u i = k)
    (free : ∀ v ∈ P, ∀ g, B.AtGap S v g → (u v : ℤ) < g) :
    Travels (twice B) S D x (progress axis B S y P 1) (u + duration P 1) := by
  obtain ⟨L,p⟩ := h.1
  have v := legal_right l
  have r := p.tick axis (clean_next v) ((a.ahead h).sync sync) ((a.ahead h).strict free) v
  exact h.add r (twice_shape a.shape) v

end SetUp
end
end FastLDMI.Distance
