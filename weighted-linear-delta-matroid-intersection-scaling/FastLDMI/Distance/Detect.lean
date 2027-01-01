import FastLDMI.Distance.Travel

/-! # Exact event labels while one or more positions move -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor Polar Motion
noncomputable section
variable {T W I K : Type} [DecidableEq W] [DecidableEq T] [DecidableEq I] [Field K]
  [Fintype T] [Fintype I] [DecidableEq K]
  {B : Tree T W} {S : Chart T I K} {D : MatrixD (Axes T I) W}
  {x y : Store (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
  {P : Finset W} {u : W → ℕ} {v : W}

def picks (axis : Axis (Axes T I)) (B : Tree T W) (S : Chart T I K)
    (y : Store (Axes T I) K) (P : Finset W) :=
  Motion.Code.choices axis (Arbor.Code.snapshot y (movers B S P))

def hit (axis : Axis (Axes T I)) (B : Tree T W) (S : Chart T I K)
    (y : Store (Axes T I) K) (P : Finset W) (v : W) :=
  ∃ i : T, B.pos i = v ∧ inl i ∈ picks axis B S y P

theorem Frame.mem_picks (a : Frame ((twice B).shorten u) S D y L) (axis : Axis (Axes T I))
    (P : Finset W) (i : T) :
    inl i ∈ picks axis B S y P ↔ i ∈ moving B S.live P ∧
      ∃ j ∈ moving B S.live P, i ≠ j ∧ Equality (plant S) y.q {inl i,inl j} := by
  let t := moving B S.live P
  have w := a.forest.toSurface
  have b : Base y.m (tight y.q y.B) (movers B S P) :=
    ⟨fun i => w.fixed _ trivial,tight_alt (w.skew (Span.all _) a.alt) _,w.isolated_at (singles S t)⟩
  rw [picks,Motion.Code.mem_choices axis (x := Arbor.Code.snapshot y (movers B S P)) b]
  refine (w.pivotable (singles S t) a.alt (inl i)).trans ?_
  simp only [terms,mem_image,Sum.inl.injEq,ne_eq,exists_exists_and_eq_and,exists_eq_right,t]

theorem Frame.hit_iff (a : Frame ((twice B).shorten u) S D y L) (axis : Axis (Axes T I))
    (r : Ahead B S y.q u) (h : v ∈ P) (b : ((twice B).shorten u).Clean v) :
    hit axis B S y P v ↔ B.AtGap S v (u v) := by
  have aux (i j : T) (n : i ≠ j) (e : B.pos i = v) (f : B.pos j = v)
      (li : i ∈ S.live) (lj : j ∈ S.live) :
      Equality (plant S) y.q {inl i,inl j} ↔
        ∃ d, Reg S.mat (axes {i,j} d) ∧ S.gap {i,j} d = u v := by
    rw [show ({inl i,inl j} : Finset (Axes T I)) = terms I {i,j} by simp [terms],zero_residual]
    refine exists_congr fun d => and_congr_right fun _ => ?_
    rw [r.residual_eq n li lj (e.trans f.symm),e]; omega
  simp only [hit,a.mem_picks,moving,mem_filter]
  constructor
  · rintro ⟨i,e,⟨li,_⟩,j,⟨lj,_⟩,n,z⟩
    have f := (a.equality (i := i) (j := j) (by exact e.symm ▸ b) li lj z).symm.trans e
    obtain ⟨d,p,g⟩ := (aux i j n e f li lj).mp z
    exact ⟨i,j,d,n,e,f,⟨by grind,p⟩,g⟩
  rintro ⟨i,j,d,n,e,f,⟨m,p⟩,g⟩
  have li := m (show i ∈ ({i,j} : Finset T) by simp)
  have lj := m (show j ∈ ({i,j} : Finset T) by simp)
  exact ⟨i,e,⟨li,e.symm ▸ h⟩,j,⟨lj,f.symm ▸ h⟩,n,(aux i j n e f li lj).mpr ⟨d,p,g⟩⟩

end
end FastLDMI.Distance
