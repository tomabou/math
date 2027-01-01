import WLMI.BodyHeight.Builders

/-!
# The actual adaptive scale search

The search may lower the scale repeatedly. Two passes suffice for all
its new nonlinear operations, independently of recursion depth or the
behavior of the fitter. This includes previously interrupted prefixes.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Model Model.Build WLMI.Flag
variable {n u d m t b J : ℕ} {w : Fin n → ℚ} {K : Type} [Field K] [DecidableEq K]

local macro "ordinary_code" : tactic =>
  `(tactic| (apply Tame.of_atoms; repeat' first | constructor | exact fun _ _ => trivial))

theorem lower_projection (i D : ℕ) :
    Tame w u 2 (tree (lowerCode D
      (atom (.snd (X:=Price i) (Y:=Price i × Wt i × ℝ × ℝ)) (K:=K)).proj₂.proj₂.proj₂).program) := by
  apply lower_scale
  ordinary_code

theorem last (i D : ℕ) : Tame w u 2 (tree (lastCode (K:=K) (n:=i) D).program) := by
  apply Tame.branch
  · apply Tame.seq
    · apply Tame.pair
      · exact lower_projection (K:=K) i D
      · ordinary_code
    · ordinary_code
  · ordinary_code
  · apply Tame.pair
    · ordinary_code
    · apply Tame.pair
      · ordinary_code
      · exact lower_projection (K:=K) i D

theorem next (i D : ℕ) : Tame w u 2 (tree (nextCode (K:=K) (n:=i) D).program) := by
  apply Tame.pair
  · ordinary_code
  apply Tame.pair
  · ordinary_code
  apply Tame.pair
  · ordinary_code
  apply Tame.pair
  · ordinary_code
  exact lower_projection (K:=K) i D

theorem request (f : Fitter K m b J) (h : Tame w u d (tree f.code.program)) :
    Tame w u d (tree (askFitCode f).program) := by
  apply Tame.seq
  · ordinary_code
  · exact h

theorem continue_search {go : Plot m → Target m} (p : Build K go t) (D : ℕ)
    (hd : 2 ≤ d) (hp : Tame w u d (tree p.program)) :
    Tame w u d (tree (useFitCode D p).program) := by
  let v := (atom (.fst (X:=Plot m) (Y:=Fit m)) (K:=K)).proj₂.proj₂.proj₂.proj₂
  have hv : Tame w u d (tree (lowerCode D v).program) := by
    apply Tame.mono _ hd
    apply lower_scale
    ordinary_code
  apply Tame.branch
  · apply Tame.seq
    · apply Tame.pair
      · ordinary_code
      · exact hv
    · ordinary_code
  · apply Tame.pair
    · ordinary_code
    · apply Tame.pair
      · ordinary_code
      · exact hv
  · apply Tame.seq
    · apply Tame.seq
      · ordinary_code
      · exact (next (K:=K) m D).mono hd
    · exact hp

theorem test_fit {go : Plot m → Target m} (p : Build K go t) (f : Fitter K m b J) (D : ℕ)
    (hd : 2 ≤ d) (hp : Tame w u d (tree p.program)) (hf : Tame w u d (tree f.code.program)) :
    Tame w u d (tree (withFitCode D f p).program) := by
  apply Tame.branch
  · apply Tame.seq
    · apply Tame.pair
      · exact (lower_projection (K:=K) m D).mono hd
      · ordinary_code
    · ordinary_code
  · ordinary_code
  · apply Tame.seq
    · apply Tame.pair
      · ordinary_code
      · exact request f hf
    · exact continue_search p D hd hp

end WLMI.BodyHeight
