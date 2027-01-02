import NR15.Crown.Shown

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}

def Supply (r : Middle.Layer F n) (z : Cabinet F) (K : Matrix (Fin n) (Fin n) F)
    (v : Grid F) :=
  ∀ i j : Fin n, i.val < (Repair.printed z).1.2 → 0 < r.hours i → r.top i = r.top j →
    currentPin n z i ≠ currentPin n z j → v i.val j.val = K i j

def job (f : Mem Bool) (z : Cabinet F) (v : Grid F) (R T : ℕ) (e : Middle.Segment) :
    Dawn.Job F := (((z,v),R,T,e),f)

theorem feed (g : Dawn.Mask r f) (w : Eligible r τ e z v R T K M x)
    (a₀ : Supply r z K v') :
    Dawn.ready (job f z v' R T e) = Dawn.lit f z v R T e := by
  suffices Middle.focus z (Dawn.quiet f v') e = Middle.focus z (Dawn.quiet f v) e by
    unfold Dawn.ready job Dawn.lit turn
    dsimp
    rw [this]
  ext i j
  by_cases a : i < (Repair.printed z).1.2
  · by_cases b : j < (Repair.printed z).1.1
    · let u := (⟨i,a.trans_le w.fit.bound⟩ : Fin n)
      let l := (⟨j,b.trans_eq w.fit.width⟩ : Fin n)
      rw [Middle.focus,Middle.focus,rectangle_in _ a b,rectangle_in _ a b]
      split
      · rfl
      next q =>
        split
        next y =>
          unfold Dawn.quiet
          split
          next y₀ =>
            have p : r.top u = r.top l :=
              Fin.ext ((w.fit.top u).symm.trans (y.trans (w.fit.top l)))
            have t : currentPin n z u ≠ currentPin n z l :=
              fun b => q ((w.typed u).trans ((congrArg Fin.val b).trans (w.typed l).symm))
            exact (a₀ _ _ a ((g _).mp y₀) p t).trans (w.matrix.2.2 u l a).symm
          rfl
        rfl
    simp [Middle.focus,rectangle,tab,a,b]
  simp [Middle.focus,rectangle,tab,a]

theorem visit (g : Dawn.Mask r f) (w : Eligible r τ e z v R T K M x)
    (a₀ : Supply r z K v') (m : Mem ℕ)
    (h : Dawn.Foot (Dawn.label r f z) f (Dawn.lit f z v R T e) z' 1 G l₀) :
    Dawn.Visit (job f z v' R T e,m) (unturn z' T e,Dawn.recorded l₀ m)
      (Dawn.total (job f z v R T e) l₀) := by
  have u : Dawn.total (job f z v' R T e) l₀ = Dawn.total (job f z v R T e) l₀ := by
    rw [Dawn.total,feed g w a₀]; rfl
  rw [← u]
  have h₁ : Dawn.Foot (Dawn.label r f z) (job f z v' R T e).2
      (Dawn.ready (job f z v' R T e)) z' 1 G l₀ := by rw [feed g w a₀]; exact h
  exact Dawn.Foot.visit (s:=job f z v' R T e) m h₁


end NR15.Crown
