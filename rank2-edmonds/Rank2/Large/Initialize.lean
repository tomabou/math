import Rank2.Large.Roll

/-! All levels begin with zero equations and identical immutable
handles. The first update of a table uses persistent replacement,
which leaves the other handles unchanged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Layers
open Matrix Finset Module Submodule Bank LevelKernels Residual Code Run

variable {m : ℕ} {J B T K : Type} [Field K] [DecidableEq K]
  [Fintype B] [Fintype T]
  {n s N b t H : ℕ} {g : Gauge K}
  {p : Zones (Fin m)} {A : Matrix (Line m) T K}
  {r : MM.Product (Line m) T (Fin s)}

/-- Emit one address tick for each layer descriptor. -/
def copies (B T : Type) (m s : ℕ) : (n : ℕ) → Code (Layer B T m s) (Tape B T m s n)
  | 0 => .addr ()
  | n+1 => .pair (.seq (.pair .arg (.addr ())) .fst) (copies B T m s n)

omit [Fintype B] [Fintype T] in
theorem copies_ok (g : Gauge K) (x : Shelf B T K m s) (n : ℕ) :
    Meets ((copies B T m s n).run (height g) x.tape)
      (tape (Series.replicate x n)) (n+1) 0 := by
  induction n with
  | zero => exact ⟨rfl,le_rfl,le_rfl⟩
  | succ n ih =>
    have hf : Meets ((Code.seq (.pair .arg (.addr ())) .fst :
        Code (Layer B T m s) _).run (height g) x.tape) x.tape 1 0 := ⟨rfl,le_rfl,le_rfl⟩
    exact (pair_meets hf ih).weaken (by omega) le_rfl

omit [Fintype B] [Fintype T] [DecidableEq K] in
theorem copy_sound {x : Shelf B T K m s}
    (hx : x.Ready g N b A p (fun _ => ∅)) (hv : x.V = ⊥)
    (n : ℕ) (e : Epoch m J K) :
    Layers.Sound g N b A p (fun _ => ∅) e (Series.replicate x n) := by
  induction n generalizing e with
  | zero => trivial
  | succ n ih =>
    rw [Series.replicate,Layers.Sound]
    exact ⟨hx,by rw [hv]; exact Recorded.empty _,ih _⟩

def emptyLabels (B : Type) (m : ℕ) := fun _ : B => (∅ : Finset (Line m))

omit [Fintype B] [Fintype T] [DecidableEq K] in
theorem copy_labels {x : Shelf B T K m s} (hj : x.J = emptyLabels B m) (n : ℕ) :
    masks (Series.replicate x n) = Series.replicate (emptyLabels B m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Series.replicate,masks,hj,ih]; rfl

def prepare (B : Type) [Fintype B] (m s n : ℕ) :
    Code (Mat (Line m) T) (Tape B T m s n) :=
  .seq (.pair (Bank.start B s) (Scheme.ident (Line m))) (copies B T m s n)

def startCost (n N k : ℕ) := 39*(N*N) + k*2 + (n+1)

theorem prepare_ok (hl : Limits r g A N b t H) (B : Type) [Fintype B]
    (p : Zones (Fin m)) (e : Epoch m J K) (n : ℕ) :
    ∃ x : Layers B T K m s n, Layers.Sound g N b A p (fun _ => ∅) e x ∧
      masks x = Series.replicate (emptyLabels B m) n ∧
      Meets ((prepare B m s n).run (height g) A) (tape x)
        (startCost n N (Fintype.card B)) (Residual.peak N H b+2) := by
  obtain ⟨Y,hy,hw⟩ := Bank.start_ok hl B
  let x : Shelf B T K m s := ⟨⊥,emptyLabels B m,Y,1⟩
  have hx : x.Ready g N b A p (fun _ => ∅) := by
    refine ⟨hy,⟨∅,Chart.initial _ _⟩,?_,Generated.zero ..⟩
    intro G _ v hv
    rw [(Submodule.mem_bot _).mp hv,Matrix.mulVec_zero]; exact zero_mem _
  have h₁ : ∀ i j : Line m,
      Meets ((Code.lit (decide (i=j)) : Code (Mat (Line m) T) _).run (height g) A)
      ((1 : Matrix (Line m) (Line m) K) i j) 1 2 := by
    intro i j
    by_cases h : i = j
    · subst j; simpa [Code.run,Meets,Run.step] using height_one g
    · simpa [Code.run,Meets,Run.step,h] using height_zero g
  have h₂ := (matrix_meets (f := fun i j => .lit (decide (i = j))) (M := 1)
    (g := g) (x := A) (A := Mat (Line m) T) h₁).weaken
    (Code.area (hl.pos.trans_le hl.chunk) hl.rows hl.rows (by decide)) le_rfl
  exact ⟨_,copy_sound hx rfl n e,copy_labels (x := x) rfl n,
    (seq_meets (pair_meets hw h₂) (copies_ok g x n)).weaken
      (by unfold startCost; omega) (by omega)⟩

end Rank2.Large.Layers
