import NR15.Flag.SluiceRay
/-! For a restricted pass only rows in the supplied list are
read. Pivot readings off this list are extended by zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sluice
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t u v a b r : ℕ} {c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {x : Job F} {y : Ids} {d : Mem (Event F)}


def read (y : Ids) (M : Mem F) (i : ℕ) := if i ∈ Tile.names y then M i else 0

def Stage (y : Ids) (a : Entry F) (M U : Mem F) :=
  ∀ i ∈ Tile.names y, U i = M i - a.2.2.2 i * read y M a.2.1

def Walk (x : Job F) (W : ℕ → Grid F) :=
  ∀ j ∈ Tile.names (cols x), ∀ i ∈ Tile.names (rows x), old x j i = W (time x 0) j i

def Each (x : Job F) (W : ℕ → Grid F) :=
  ∀ t < depth x, ∀ j ∈ Tile.names (cols x),
    Stage (rows x) ((path x).2 t) (W t j) (W (t+1) j)

variable (s : Law x n) {W : ℕ → Grid F} (a₀ : Walk x W) (a₁ : Each x W)
include s a₁

theorem unchanged (h : t < depth x) (p : j ∈ Tile.names (cols x)) :
    read (rows x) (W (time x t) j) (pivot x t) =
    read (rows x) (W (pass x t) j) (pivot x t) := by
  by_cases y : pivot x t ∈ Tile.names (rows x)
  · obtain ⟨q,z⟩ := s.mark
    have d : (here x t).2.2.2 (pivot x t) = 0 := (z _ (pass_lt h)).diag y
    have e := a₁ _ (pass_lt h) j p _ y
    change W (_+1) _ _ = W _ _ _ - (here x t).2.2.2 _ * _ at e
    simp only [d,zero_mul,sub_zero] at e
    rcases touch h with ⟨m,_⟩|⟨m,_⟩ <;> simp only [read,ite_eq_left y,m,e]
  simp only [read,ite_eq_right y]

theorem advance (h : t < depth x) (p : j ∈ Tile.names (cols x)) (v : i < (rows x).1) :
    W (time x t) j ((rows x).2 i) +
      Shear.coef (chart x) i t * W (time x t) j ((rows x).2 (Shear.tip (chart x) t)) =
    W (time x (t+1)) j ((rows x).2 i) := by
  have e := a₁ _ (pass_lt h) j p _ (named v)
  change W (_+1) _ _ = W _ _ _ - (here x t).2.2.2 _ * read _ _ (pivot x t) at e
  have w := unchanged s a₁ h p
  by_cases y : pivot x t ∈ Tile.names (rows x)
  · have ⟨l,q,r⟩ := mem_image.mp y
    have b : num (rows x) (pivot x t) ≠ 0 := by
      rw [← r,numbered s.indexes (mem_range.mp q)];omega
    simp only [read,ite_eq_left y] at w e
    have u := (s.valid h).2 (show pivot x t ∈ _ from mem_image.mpr ⟨_,q,r⟩)
    rw [u,w,coef v h]
    change _ + (if num (rows x) (pivot x t) = 0 then 0 else cost x i t) * _ = _
    rw [ite_eq_right b]
    unfold cost
    cases u₀ : back x
    · have b : time x t = pass x t ∧ time x (t+1) = pass x t+1 := by
        simp [time,pass,move,visit,u₀]
      simp only [b.1,b.2,e,Bool.false_eq_true,ite_false,neg_mul,sub_eq_add_neg]
    have b : time x t = pass x t+1 ∧ time x (t+1) = pass x t := by
      simp only [time,pass,move,visit,u₀,ite_true];omega
    simp only [b.1,b.2,e,ite_true,sub_add_cancel]
  simp only [read,ite_eq_right y,mul_zero,sub_zero] at e
  rw [silent h v y,zero_mul,add_zero]
  rcases touch h with ⟨u,l⟩|⟨u,l⟩ <;> rw [u,l,e]

end NR15.Flag.Aux.Sluice

