import NR15.Tier.QdTrials
import NR15.Tier.PgInputs
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR15.Log NR15.Ruler NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m l b r d : ℕ} [NeZero n]
  {i j : Fin n} {x y : Fin n → F} {f g : Mem F}
  {A B G K D V₁ V₂ : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {z : Ledger F} {op : Sparse.Diagonal F} {X Y : Grid F}

variable {P : Type} {a : ι → P} {u v : ι → Grid F}
  {p q : ι → Log.Book F} {y : ι → Ledger F} {o : ι → Sparse.Diagonal F}
  {r₀ d₀ b₀ c₀ k₀ : ι → ℕ} {j₀ : ι → Grid F × Grid F}

variable {logs : ι → Log.Pair F} {ls : Log.Pair F}


variable {ξ : ℕ → Fin n → F}
theorem trials_correct (h : Shoal.Probe op ls l G D)
    (t : Mouth.Lists X n m ξ) :
    Mouth.Lists (trials n m op ls X) n m (Bank.Signals D ξ) := by
  intro i b k a
  let Z := mirror m n X
  have w : View n (Z k) (ξ k) := by
    intro j b
    unfold Z
    rw [mirror,rectangle_in _ a b,t _ b _ a]
  have u := (h.old.undo Z true a).backward_eq h.units.1
  rw [full (ξ k) _ w] at u
  have v : View n (Log.undo m true ls.1 Z k) (product n ls.1 *ᵥ ξ k) :=
    fun i _ => congrFun u i
  have s := line_trim (separated (G:=G) (d:=n) (fun i j _ => iff_of_true i.isLt j.isLt)) h.lines a v
  have f := (h.new.act (sway m n op (Log.undo m true ls.1 Z)) true a).forward_eq h.units.2
  rw [full _ _ s] at f
  rw [trials,mirror,rectangle_in _ b a,Bank.Signals,h.action,
      ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact congrFun f i

end NR15.Transmit

