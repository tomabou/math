import NR15.Flag.TorchDelta
/-! Passage of a row across all slots below its owner. Its values
at each unoccupied exit can already be read in real coordinates. -/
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


def Sent (p : Level.Sound N x) (q r : Slot x) (c : Bool)
    (E : Pullback F N) (φ : Dual F (Fin N → F)) (V : Mem F) :=
  Trace E (Fold.Core p r) (fun _ => bot r+1) φ V ∧
  ((c = true ∨ q ≠ r) → Trace E (Body p r \ Fold.Core p r) (Flood.entry p r) φ V)

theorem dispatch (u : Above p₀ q q₀) (h : c = true ∨ q ≠ q₀)
    (a : Trace E (Body p₀ q₀) (fun _ => top q₀) φ (row₀ (time q₀))) :
    Sent p₀ q q₀ c E φ (row₀ (time q₀+1)) := by
  change Sent _ _ _ _ _ _ (change ((want₀,time q₀),row₀ (time q₀)))
  have v := (b.test (c:=c)).mpr u
  have t : (c || decide (q.val ≠ q₀.val)) = true := by
    simpa only [Bool.or_eq_true,decide_eq_true_eq,ne_eq,Fin.val_inj] using h
  unfold change ink chalk
  simp only [b.pair,v,Bool.true_and,b.slot,t]
  have e := (b.pale q₀).apply a
  constructor
  · apply (b.heavy q₀).apply
    intro i h
    have r := e i (Fold.shrink _ _ h)
    rw [Flood.entry_core h] at r
    exact r
  intro _ i h
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  exact (apply_off (z:=((B.2.2 q₀.val).1,true)) (b.heavy q₀).names n).trans (e _ m)

include sample
theorem owner : Sent p₀ q q c E φ (row₀ (time q+1)) := by
  cases c
  · change Sent _ _ _ _ _ _ (change (((B,q.val,false),time q),
      scanAt (B,q.val,false) (time q)))
    have h := (b.test (c:=false)).mpr (Above.refl p₀ q)
    unfold change ink chalk
    simp only [b.pair,h,Bool.true_and,b.slot,ne_eq,not_true_eq_false,decide_false,
      Bool.false_or,apply_skip,b.opening le_rfl]
    exact ⟨(b.heavy q).apply ((b.heavy q).start_row sample),by simp⟩
  apply b.dispatch (Above.refl _ _) (Or.inl rfl)
  rw [b.opening le_rfl]
  have l : start (B.2.2 q.val).2 = start (B.2.2 q.val).1 := by
    rw [start,start,(b.heavy q).center,(b.pale q).center]
  change Trace E (Body p₀ q) (fun _ => top q) φ (start (B.2.2 q.val).1)
  exact l ▸ (b.pale q).start_row sample

theorem sent (u : Above p₀ q q₀) :
    Sent p₀ q q₀ c E φ (row₀ (time q₀+1)) := by
  induction q₀ using WellFounded.induction (measure (time (x:=x))).wf with
  | h r ih =>
    by_cases d : q = r
    · subst r
      exact b.owner sample
    obtain ⟨a,h,t⟩ := u.lift d
    apply b.dispatch u (.inr d)
    intro i m
    rw [b.linked t m,t.1]
    exact (ih a (child_before t) h).1 i (t.2 m)

end Certified
end NR15.Flag.Aux.Torch
