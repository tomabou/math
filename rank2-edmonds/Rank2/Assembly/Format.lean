import Rank2.Assembly.Encode

/-! Repacking the core with explicit scalar reads and writes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Code
variable [DecidableEq K]

def staticEntry : Box m → Box m → Code (Buf m) Scalar
  | .inl _, _ => .lit false
  | .inr i, .inl j => .sub (.lit false) (get (.seq .snd .fst) i j)
  | .inr i, .inr j => .lit (decide (i = j))

def factorL : Box m → Line m → Code (Buf m) Scalar
  | .inl i, j => get .fst i j
  | .inr i, j => get (.seq .snd .snd) i j

def factorR : Line m → Box m → Code (Buf m) Scalar
  | _, .inl _ => .lit false
  | i, .inr j => .lit (decide (i = j))

def format (m : ℕ) : Code (Buf m) (Instance m) :=
  .pair (matrix fun i j => staticEntry (box m i) (box m j))
    (.pair (.tab fun l => matrix fun i r => factorL (box m i) (l,r))
      (.tab fun l => matrix fun r j => factorR (l,r) (box m j)))

theorem static_ok (hB : B.Small g b) (i j : Box m) :
    Meets ((staticEntry i j).run (height g) B.buf) (constant B i j) 6 (b+5) ∧
    height g (constant B i j) ≤ b+5 := by
  have h₀ := height_zero g
  have h₁ := height_one g
  rcases i with i|i
  · cases j <;> simp [staticEntry,constant,Meets,Code.run,Run.step] <;> omega
  · rcases j with j|j
    · have h := height_sub h₀ (hB.2.1 i j)
      simp [staticEntry,constant,Meets,Code.sub,Code.get,atIdx,Code.run,Run.step,
        Run.bind,Run.pure,Core.buf,Arith.eval,Arith.cost]
      rw [zero_sub] at h
      omega
    · by_cases he : i = j <;>
        simp [staticEntry,constant,Meets,Code.run,Run.step,one_apply,he] <;> omega

theorem factorL_ok (hB : B.Small g b) (i : Box m) (j : Line m) :
    Meets ((factorL i j).run (height g) B.buf) (cols B i j) 4 0 ∧
    height g (cols B i j) ≤ b+5 := by
  rcases i with i|i
  · exact ⟨⟨rfl,le_rfl,le_rfl⟩,(hB.1 i j).trans (by omega)⟩
  · exact ⟨⟨rfl,le_rfl,le_rfl⟩,(hB.2.2 i j).trans (by omega)⟩

theorem factorR_ok (i : Line m) (j : Box m) :
    Meets ((factorR i j).run (height g) B.buf) (rows m K i j) 1 2 ∧
    height g (rows m K i j) ≤ 2 := by
  rcases j with j|j
  · exact ⟨⟨rfl,le_rfl,height_zero g⟩,height_zero g⟩
  · by_cases he : i = j <;> simp [factorR,rows,Meets,Code.run,Run.step,
      he,height_one,height_zero]

def formatW (m : ℕ) := matCost (side m) (side m) 6 +
    (m*(matCost (side m) 2 4+2) + m*(matCost 2 (side m) 1+2))

theorem format_ok (hB : B.Small g b) :
    Meets ((format m).run (height g) B.buf) (instanceOf B) (formatW m) (b+5) ∧
      InputBound g (b+5) (instanceOf B) := by
  have h₁ := Code.tab_meets (fun i => Code.tab_meets
    (fun j => (static_ok hB (box m i) (box m j)).1))
  have h₂ := Code.tab_meets (fun l : Fin m => Code.tab_meets (fun i =>
    Code.tab_meets (fun r => (factorL_ok hB (box m i) (l,r)).1)))
  have h₃ := Code.tab_meets (fun l : Fin m => Code.tab_meets (fun r =>
    Code.tab_meets (fun j => (factorR_ok (g := g) (B := B) (l,r) (box m j)).1)))
  simp only [Fintype.card_fin] at h₁ h₂ h₃
  exact ⟨(pair_meets h₁ (pair_meets h₂ h₃)).weaken le_rfl (by omega),
    fun i j => (static_ok hB (box _ i) (box _ j)).2,
    fun i j => (factorL_ok hB (box _ i) j).2,
    fun i j => (factorR_ok (g := g) (B := B) i (box _ j)).2.trans (by omega)⟩

end Rank2.Assembly
