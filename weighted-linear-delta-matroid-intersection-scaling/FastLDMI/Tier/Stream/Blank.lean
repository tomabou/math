import FastLDMI.Tier.Stream.Head

/-! # Blank auxiliary rows stay blank until their own event -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material


def FreeAt (G : Grid (Fin m) (Fin n) K) (v : Fin n) := ∀ j, G (inr v) j = 0

namespace FreeAt
variable {R : Grid (Fin m) (Fin n) K} {v : Fin n}

theorem test : FreeAt R v ↔ ∀ x, (R *ᵥ x) (inr v) = 0 := by
  constructor
  · intro h x
    unfold FreeAt at h
    simp [mulVec,dotProduct,h]
  intro h j
  simpa [mulVec,Star.dot_unit] using h (Star.unitVec K j)

theorem plus (t : FreeAt R v) (B : Sq K m) : FreeAt (R + Frontier.pad (Fin n) B) v := by
  intro j
  unfold FreeAt at t
  cases j <;> simp [Frontier.pad,t]

theorem move (t : FreeAt R v) (B : Sq K m) :
    FreeAt ((act (Fin n) B)ᵀ * R * act (Fin n) B) v := by
  apply test.mpr
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,act_back]
  exact test.mp t _

theorem attach (t : FreeAt R v) (p : v ≠ u) (i : Fin m) :
    FreeAt (R + tie K i u) v := by
  intro j
  unfold FreeAt at t
  simp [tie,spoke,t,vecMulVec_apply,Star.delta,p]

theorem transfer (t : FreeAt R v) (p : v ≠ u) (i : Fin m) :
    FreeAt (relocate R i u) v := by
  apply test.mpr
  intro x
  rw [relocate_aux,if_neg p]
  exact test.mp t _

theorem change (t : FreeAt R v) (q : v ≠ w) (p : v ≠ u) (F : Packet (Fin m) K) :
    FreeAt (F.opened R w u) v :=
  ((((t.transfer q _).plus _).move _).transfer p _)

omit [Fintype V] in
theorem head (e : V ≃ Fin m) (a : Good s)
    (t : FreeAt (Pending.decode G) v) (q : v ≠ w) (p : v ≠ u) :
    FreeAt (Pending.decode (applyList G (beginCode e s w u))) v := by
  rw [beginCode]
  cases g : s.frame with
  | none =>
    simp only [applyList,List.foldl_cons,List.foldl_nil,Instruction.apply,Pending.decode_link]
    exact t.attach p _
  | some f =>
    obtain ⟨_,_,_,_,_,d⟩ := a.receipt _ g
    simp only [Tier.Emit.computed d]
    exact t.change q p _
end FreeAt

end
end FastLDMI.Tier.Stream
