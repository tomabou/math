import FastLDMI.Tier.Replay.Run

/-! # The old and new maps respect the staged grouping -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Replay
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional Route
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}

variable {z : Locus policy F}


theorem coarser (z : Locus policy F) (e : V ≃ Fin m) (α : Fin k) :
    Merges (z.group e α) (z.group e (α.val+1)) :=
  fun _ _ v => (z.step α).finer v

theorem scope_fixed (z : Locus policy F) (e : V ≃ Fin m) (α : Fin k) :
    Closed (z.group e (α.val+1)) (Trial.region e (F α)) := by
  intro i j t
  rw [z.scope,z.scope,Track.contains,Track.contains,t]

theorem chain_grouped (z : Locus policy F) (e : V ≃ Fin m) (d : t ≤ k) :
    Grouped (z.group e t) (z.entry e t d) := by
  induction t with
  | zero => exact (z.stored_grouped e (Nat.zero_le _)).slide
  | succ t ih =>
    let α : Fin k := ⟨t,d⟩
    have m : Grouped (z.group e (α.val+1)) (motion e (F α)) :=
      Grouped.confined (z.confined e α) fun _ _ a b => z.together a b
    exact m.mul ((ih (Nat.le_of_succ_le d)).coarser (coarser z e α))

theorem combine_grouped {g : Fin m → V} (a : Grouped g A) (u : Grouped g A₁)
    (D : Finset (Fin m)) : Grouped g (combine A A₁ D) :=
  (u.mul (Grouped.turn ..)).mul a.inverse

theorem pre_projects (z : Locus policy F) (e : V ≃ Fin m) (v : Reform.Archive K k m) (α : Fin k) :
    Projects (pre z e v α) (Reform.basisAt v α) := (projects_basis _).slide_left _

theorem stage_between (z : Locus policy F) (e : V ≃ Fin m)
    (v : Reform.Archive K k m) (α : Fin k) :
    Between (z.group e α) (feeAt z e v α) :=
  enter_between (coarser ..) _

theorem last_between (z : Locus policy F) (e : V ≃ Fin m) (v : Reform.Archive K k m) :
    Between (z.group e k) (finish z e v) :=
  remainder_between _ _ 

namespace Run
variable (h : Run z r e B X D v R)
include h

theorem local_fan (α : Fin k) :
    Trial.Confined (Trial.region e (F α)) (Reform.localFan v α) := by
  intro i j n
  by_cases x : i = (v.plan.step α).hub
  · subst i
    have b := h.correct.center z.ordered h.answers α
    refine ⟨b,?_⟩
    by_cases y : (v.plan.step α).hub = j
    · exact y ▸ b
    by_contra d
    apply n
    simp [Reform.localFan,fan,h.correct.localRow z.ordered h.answers α d,y]
  exact (n (by rw [Reform.localFan,fan,updateRow_ne x])).elim

theorem fan_grouped (α : Fin k) :
    Aligned (z.group e (α.val+1)) (Reform.localFan v α) :=
  Aligned.confined (h.local_fan α) fun _ _ a b => z.together a b

theorem basis_grouped (d : t ≤ k) :
    Aligned (z.group e t) (Reform.basisAt v t) := by
  induction t with
  | zero => exact Aligned.one _
  | succ t ih =>
    let α : Fin k := ⟨t,d⟩
    rw [Reform.basis_step v α]
    exact (h.fan_grouped α).mul ((ih (Nat.le_of_succ_le d)).coarser (coarser z e α))

theorem stage_grouped (d : t ≤ k) :
    Grouped (z.group e t) (stageMap z e D v t d) :=
  combine_grouped (chain_grouped ..)
    ((aligned_diagonal _ _).slide.mul (h.basis_grouped d).basis) _

theorem pre_grouped (α : Fin k) :
    Grouped (z.group e (α.val+1)) (pre z e v α) :=
  (aligned_diagonal _ _).slide.mul
    ((h.basis_grouped α.isLt.le).coarser (coarser z e α)).basis

theorem before_grouped (α : Fin k) :
    Grouped (z.group e (α.val+1)) (beforeFan z e D v α) :=
  combine_grouped (chain_grouped ..) (h.pre_grouped α) _


end Run

end
end FastLDMI.Tier.Replay
