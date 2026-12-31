import Rank2.Large.Observations

/-! Input preparation. The immutable dictionary columns, transpose
of the right endpoint, zero chart, and zero point are all tabulated
by charged elementary programs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype U]
  [Field K] [DecidableEq K] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

abbrev Input (d m : ℕ) (I J : Type) := Both (Point d) (Original m I J)
abbrev Seeds (d m : ℕ) (I J : Type) :=
  Both (Kit d m I J) (Both (Control.Source m I J) (History.Source m I J))

def seeds (z : Fin d → K) (D : Instance m I J K) : Seeds d m I J K :=
  (kit z D 0,(D.L,D.Rᵀ),D.Rᵀ,raw D.C D.L)

def rawCode :
    Code (Input d m I J) (Mat (Line m) (AddrSet (Line m) I)) :=
  matrix fun i j =>
    match j with
    | .inl k => get (.seq .snd (.seq .snd .fst)) k i
    | .inr (.inl k) => get (.seq .snd .fst) k i
    | .inr (.inr k) => .lit (decide (i = k))

def prepare : Code (Input d m I J) (Seeds d m I J) :=
  .pair (.pair (.pair .snd (.tab fun _ => .lit false))
    (.pair .fst (matrix fun _ _ => .lit false)))
    (.pair (.pair (.seq .snd .fst) (.seq (.seq .snd (.seq .snd .snd)) .tr))
      (.pair (.seq (.seq .snd (.seq .snd .snd)) .tr) rawCode))

def prepareCost (P : Program d m s q c I J C U B) := m*3 + 52*(P.kernels.N*P.kernels.N)

omit [Fintype J] in
theorem rawCode_ok (z : Fin d → K) (D : Instance m I J K) (g : Gauge K) :
    Reads g rawCode (z,D.data) (raw D.C D.L)
      (matCost (Fintype.card (Line m)) (Fintype.card (AddrSet (Line m) I)) 4) 2 := by
  apply matrix_meets
  rintro i (k | k | k)
  · exact ⟨rfl,le_rfl,Nat.zero_le _⟩
  · exact ⟨rfl,le_rfl,Nat.zero_le _⟩
  · change Meets ((Code.lit (A := Input d m I J) (decide (i = k))).run
      (height g) (z,D.data)) ((1 : Matrix (Line m) (Line m) K) i k) 4 2
    by_cases hi : i = k
    · simpa [Code.run,Meets,Run.step,Matrix.one_apply,hi] using height_one g
    · simpa [Code.run,Meets,Run.step,Matrix.one_apply,hi] using height_zero g

theorem prepare_ok (hf : P.Fits) (z : Fin d → K) (D : Instance m I J K) (g : Gauge K) :
    Meets (prepare.run (height g) (z,D.data)) (seeds z D) (prepareCost P) 2 := by
  let u : Input d m I J K := (z,D.data)
  have h₁ : Meets ((Code.snd : Code (Input d m I J) _).run (height g) u) D.data 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.tab (fun _ => .lit false) :
      Code (Input d m I J) (Point m)).run (height g) u) 0 (m*3) 2 := by
    have h := Code.tab_meets (fun _ : Fin m => show Meets
      ((Code.lit (A := Input d m I J) false).run (height g) u) 0 1 2
      from ⟨rfl,le_rfl,height_zero g⟩)
    rw [Fintype.card_fin] at h
    exact h
  have h₃ : Meets ((Code.fst : Code (Input d m I J) _).run (height g) u) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₄ : Reads g (matrix fun _ _ => .lit false) (A := Input d m I J) u
      (0 : Matrix (Line m) (Line m) K) (13*(P.kernels.N*P.kernels.N)) 2 := by
    exact (matrix_meets (g := g) (M := 0) (x := u)
      (f := fun (_ : Line m) (_ : Line m) => .lit false)
      (w := 1) (H := 2) (fun _ _ => ⟨rfl,le_rfl,height_zero g⟩)).weaken
      (Code.area P.full.pos hf.labels hf.labels (by decide)) le_rfl
  have h₅ : Meets ((Code.seq .snd .fst : Code (Input d m I J) _).run (height g) u)
      D.L 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₆ : Meets ((Code.seq .snd (.seq .snd .snd) : Code (Input d m I J) _).run (height g) u)
      D.R 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₇ := seq_meets h₆ (tr_meets g D.R P.full.pos hf.labels hf.cols)
  have h₈ := (rawCode_ok z D g).weaken
    (Code.area P.full.pos hf.labels hf.data (by decide)) le_rfl
  have h := pair_meets (pair_meets (pair_meets h₁ h₂) (pair_meets h₃ h₄))
    (pair_meets (pair_meets h₅ h₇) (pair_meets h₇ h₈))
  exact h.weaken (by unfold prepareCost; omega) (by decide)

end Rank2.Large.Trial
