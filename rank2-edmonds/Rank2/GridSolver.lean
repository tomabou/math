import Rank2.Tournament

/-! An unconditional solver. The full grid has an exponential cost in m.
The same routines also give efficient base cases for bounded-size restrictions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

abbrev Solver (n p m : ℕ) := Code (Data n p m) (Both Index (Mask m))

namespace Grid
open Run Code Pencil Elim

variable {n p m C G w t b N H : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def restore (m : ℕ) : Code (Both Index (Scores m)) (Both Index (Mask m)) :=
  .pair (.minus (.plus .fst (.seq .snd .fst)) (.number (2*m)))
    (.seq .snd (.seq .snd .snd))

def assemble (q : Pre n p m) (f : Solve (Box m) (Box m)) : Solver n p m :=
  q.seq ((Code.pair .fst (.seq .snd (search f))).seq (restore m))

def Report (q : Solver n p m) (g : Gauge K) (a : Data n p m K) (w b : ℕ) : Prop :=
  ∃ s : Support m,
    Meets (q.run (height g) a) (rank a (Support.all m),s) w b ∧
    Minimum a s ∧ Optimal a s ∧ Witness a (rank a (Support.all m)) s

theorem Report.weaken {q : Solver n p m} {a : Data n p m K}
    (h : Report q g a w b) (hw : w ≤ t) (hb : b ≤ H) : Report q g a t H := by
  obtain ⟨s,hr,hh⟩ := h
  exact ⟨s,hr.weaken hw hb,hh⟩

def preprocessBits (C G n p m b : ℕ) :=
  let L := 2 * extent n p m
  Compress.prepareH L (C*L) (G*(4*L)) b

def gridBits (C G G' n p m b : ℕ) :=
  let N := 4 * width m
  let h := preprocessBits C G n p m b
  h + solveH N (G'*(4*N)) (h+7)

theorem assemble_correct {G' : ℕ} {q : Pre n p m} (hq : Prepared q w C G)
    {f : Solve (Box m) (Box m)} (hf : Gauss f t (4*(4*width m)) (G'*(4*(4*width m))))
    {a : Data n p m K} (ha : InputBound g b a) :
    Report (assemble q f) g a (w + searchW (4*width m) m t + 3) (gridBits C G G' n p m b) := by
  obtain ⟨B,hr,hB,hc⟩ := hq K g b a ha
  obtain ⟨c,hc',hh⟩ := search_meets hf hB (by unfold width; omega) (by unfold width; omega)
  obtain ⟨he,hm⟩ := best hc hh
  have ho := hm.optimal
  refine ⟨active c,?_,hm,ho,ho.witness⟩
  have h₁ : Meets ((Code.fst : Code (Both Index (Buf m)) _).run
      (height g) ((base a).rank,B.buf)) (base a).rank 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd : Code (Both Index (Buf m)) _).run
      (height g) ((base a).rank,B.buf)) B.buf 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((restore m).run (height g) ((base a).rank,score B c))
      (rank a (Support.all m),active c) 3 0 := by
    change ((base a).rank + (point B c).rank - 2*m,active c) = _ ∧ 3 ≤ 3 ∧ 0 ≤ 0
    rw [he,Nat.add_sub_cancel_left]
    exact ⟨rfl,le_rfl,le_rfl⟩
  have hout := seq_meets hr (seq_meets (pair_meets h₁ (seq_meets h₂ hc')) h₃)
  exact hout.weaken (by omega) (by dsimp only [gridBits,preprocessBits]; omega)

def trivial (n p m : ℕ) : Solver n p m :=
  .pair (.number 0) (label (fun _ => false))

theorem empty_correct (h : n = 0 ∨ p = 0) (a : Data n p m K) (g : Gauge K) :
    Report (trivial n p m) g a (1+3*m) 0 := by
  have he (s : Support m) : rank a s = 0 := by
    unfold rank fracRank
    apply Nat.eq_zero_of_le_zero
    rcases h with hi | hj
    · apply (Matrix.rank_le_card_height _).trans
      simp [hi]
    · apply (Matrix.rank_le_card_width _).trans
      simp [hj]
  let s : Support m := fun _ => false
  have hmin : Minimum a s :=
    ⟨by rw [he,he],fun _ _ => by simp [Support.weight, Support.elems,s]⟩
  have h₁ : Meets ((Code.number 0 : Code (Data n p m) Index).run (height g) a) 0 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨s,?_,hmin,hmin.optimal,hmin.optimal.witness⟩
  rw [he]
  exact pair_meets h₁ (label_meets _ a s)

end Grid
end Rank2
