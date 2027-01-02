import NR15.Flag.CrossJoin
/-! Simultaneous logical histories implement a single fast
traversal. The physical path is always stored forward. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}


open Sluice
variable {J : Rotor.Job F}

theorem shift (h : t < n) :
    move n back t = beginAt back (visit n back t) (visit n back t + 1) ∧
    move n back (t+1) = beginAt back (visit n back t + 1) (visit n back t) := by
  cases back <;> simp [move,visit,beginAt] <;> omega

theorem first (n : ℕ) (b : Bool) : move n b 0 = beginAt b 0 n := by
  simp [move,beginAt]

theorem last (n : ℕ) (b : Bool) : move n b n = beginAt b n 0 := by
  simp [move,beginAt]

theorem apply_begin {A B : Type} (f : A → B) (b : Bool) (a c : A) :
    f (beginAt b a c) = beginAt b (f a) (f c) := by cases b <;> rfl

theorem Journey.valid (a : Journey d o n c l back (beginAt back G H) (beginAt back H G)) :
    ∃ W : ℕ → Mem F, W 0 = G ∧ W n = H ∧ ∀ i < n,
      Rotor.works (reel (d (o+visit n back i)) c) l back (W i) (W (i+1)) := by
  obtain ⟨X,b,e,r⟩ := a
  refine ⟨fun i => X (move n back i),?_,?_,?_⟩
  · dsimp only
    rw [first,apply_begin X,b,e]
    cases back <;> rfl
  · dsimp only
    rw [last,apply_begin X,e,b]
    cases back <;> rfl
  intro i h
  dsimp only
  rw [(shift (back:=back) h).1,(shift (back:=back) h).2,apply_begin X,apply_begin X]
  exact r _ (visit_lt h)

variable {P₀ P₁ : ℕ → Claim F}
    (tape : ∀ i < J.1.1, J.1.2 i = reel (d (o+i)) c)
    (each : ∀ j ∈ Tile.names J.2.1.1, Pass d o J.1.1 c J.2.1.2.2 J.2.2.1 S (P₀ j) (P₁ j))
    (start : ∀ j ∈ Tile.names J.2.1.1, beginAt J.2.2.1 (P₀ j) (P₁ j) (J.2.2.2 j))

include tape each start
theorem schedule : ∃ W, Rotor.Valid J W ∧
    ∀ j ∈ Tile.names J.2.1.1,
      beginAt J.2.2.1 (P₁ j) (P₀ j) (W J.1.1 j) ∧ hold S (J.2.2.2 j) (W J.1.1 j) := by
  have e (j : ℕ) : ∃ W : ℕ → Mem F, W 0 = J.2.2.2 j ∧
      (j ∈ Tile.names J.2.1.1 →
        (beginAt J.2.2.1 (P₁ j) (P₀ j) (W J.1.1) ∧ hold S (J.2.2.2 j) (W J.1.1)) ∧
        ∀ i < J.1.1, Rotor.works (J.1.2 (visit J.1.1 J.2.2.1 i)) J.2.1.2.2 J.2.2.1
          (W i) (W (i+1))) := by
    by_cases y : j ∈ Tile.names J.2.1.1
    · obtain ⟨H,k,g,v⟩ := each j y _ (start j y)
      obtain ⟨W,b,l,r⟩ := v.valid
      refine ⟨W,b,fun _ => ⟨l.symm ▸ And.intro k g,?_⟩⟩
      intro i h
      rw [tape _ (visit_lt h)]
      exact r i h
    exact ⟨fun _ => _,rfl,fun b => (y b).elim⟩
  choose W h k using e
  refine ⟨fun t j => W j t,⟨(funext h).symm,?_⟩,fun j y => (k j y).1⟩
  exact fun t z i p => (k _ (named p)).2 _ z

theorem traverse (r : ℕ) (a : Rotor.Sound J.1 r) (b : Rotor.Sized J.1 J.2.1 n r)
    (j : ℕ) (p : j ∈ Tile.names J.2.1.1) :
    beginAt J.2.2.1 (P₁ j) (P₀ j) (Rotor.result J j) ∧ hold S (J.2.2.2 j) (Rotor.result J j) := by
  obtain ⟨W,f,e⟩ := schedule tape each start
  have ⟨i,w,h⟩ := mem_image.mp p
  rw [← h,f.result_at a b (mem_range.mp w)]
  exact e _ (named (mem_range.mp w))

end NR15.Flag.Aux.Crossing

