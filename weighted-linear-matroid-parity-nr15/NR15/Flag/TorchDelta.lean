import NR15.Flag.TorchScan
/-! Above the target slot and between consecutive ancestors the
dual row retains its local coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}

variable {B : Plan F} (b : Certified x s E p₀ B)
    (sample : ∀ Z, φ (E (atDepth q c) Z) = Z (hub p₀ q))
local notation "want₀" => ((B,q.val,c) : Want F)
local notation "row₀" => (scanAt want₀)

namespace Certified
include b


theorem length : size B = (Level.directory x).1 := by rw [size,b.book];rfl
theorem slot : atSlot (want₀,time q₀) = q₀.val := by
  change B.2.1 (time q₀) = _
  rw [b.order,queue_time]
theorem pair : pairAt (want₀,time q₀) = B.2.2 q₀.val := by rw [pairAt,b.slot]
theorem test : below (want₀,time q₀) = true ↔ Above p₀ q q₀ := by
  rw [below,b.slot]
  change Above.test B.1 q.val q₀.val = true ↔ _
  rw [b.book,Above.test_ok p₀]

theorem skip (h : ¬Above p₀ q q₀) : row₀ (time q₀+1) = row₀ (time q₀) := by
  change change ((want₀,time q₀),row₀ (time q₀)) = _
  have y := Bool.eq_false_iff.mpr (mt (b.test (c:=c)).mp h)
  rw [change,ink,chalk,y]
  rfl

theorem outside (h : i₀ ∉ Body p₀ q₀) :
    row₀ (time q₀+1) i₀.val = row₀ (time q₀) i₀.val := by
  change change ((want₀,time q₀),row₀ (time q₀)) _ = _
  unfold change
  refine (apply_off (z:=ink (want₀,time q₀)) ?_ (show i₀ ∉ Fold.Core p₀ q₀ from fun w => h (Fold.shrink p₀ q₀ w))).trans ?_
  · simp only [ink,b.pair]
    exact (b.heavy q₀).names
  refine apply_off (z:=chalk (want₀,time q₀)) ?_ h
  simp only [chalk,b.pair]
  exact (b.pale q₀).names

theorem same (n m : ℕ) (l : n ≤ m) (u : m ≤ size B)
    (v : ∀ r : Slot x, n ≤ time r → time r < m → i₀ ∉ Body p₀ r) :
    row₀ m i₀.val = row₀ n i₀.val := by
  induction m,l using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    obtain ⟨r,rfl⟩ := covers x m (by rw [b.length] at u;exact u)
    rw [b.outside (v _ h (Nat.lt_succ_self _))]
    exact ih (by omega) (fun r a b => v r a (by omega))

theorem opening (y : t ≤ time q) : row₀ t = zeroAt want₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨r,rfl⟩ := covers x t (y.trans (time_bound q).le)
    have h : q ≠ r := fun h => by subst r;omega
    rw [b.skip (fun a : Above p₀ q r => (a.passed h).not_ge (by omega))]
    exact ih (by omega)

theorem linked (h : Fold.Child p₀ q₁ q₀) (u : i₀ ∈ Body p₀ q₀) :
    row₀ (time q₀) i₀.val = row₀ (time q₁+1) i₀.val :=
  b.same _ _ (child_before h) (by rw [b.length];exact (time_bound q₀).le)
    (fun _ a l => child_gap h u a l)

end Certified
end NR15.Flag.Aux.Torch
