import FastLDMI.Tier.Visible.Pivot
import FastLDMI.Tier.Replay.Produce

/-! # Conjugating a local edit by a block-diagonal translation -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Visible
open Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}

variable {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}

section
open Trial
variable {I : Type} [DecidableEq I] [Fintype I] {C : I → Prop} {A₀ : Matrix I I K}
  {f : Matrix I I K → Matrix I I K}

theorem translated (a : Acts C f)
    (d : ∀ i j, A₀ i j ≠ 0 → (C i ↔ C j)) :
    Acts C (fun R => f (R - A₀) + A₀) := by
  classical
  let B := Matrix.of fun i j => if C i then A₀ i j else 0
  have u : Supported C B := by
    intro i j h
    by_cases p : C i
    · have t : A₀ i j ≠ 0 := by simpa [B,p] using h
      exact ⟨p,(d _ _ t).mp p⟩
    exact (h (if_neg p)).elim
  have v : Supported (fun i => ¬C i) (A₀-B) := by
    intro i j h
    by_cases p : C i
    · simp [B,p] at h
    have t : A₀ i j ≠ 0 := by simpa [B,p] using h
    exact ⟨p,mt (d _ _ t).mpr p⟩
  have s := Pass.commute a (.add v) (fun i p g => g p)
  have q : (fun R => f (R-A₀)+A₀) = (fun R => f (R+ -B)+B) := by
    funext R
    have b : R + -B = R - A₀ + (A₀-B) := by abel
    rw [b,s (R-A₀)]
    dsimp
    rw [add_assoc,sub_add_cancel]
  rw [q]
  exact ((Acts.add u.minus).thenDo a).thenDo (.add u)
end

def offset (k : ℕ) (M : Sq K m) := Frontier.pad (Fin (k+k)) (-M)

theorem aligned (z : Route.Locus t F) (e : V ≃ Fin m) (α : Fin k)
    (i j : Fin m ⊕ Fin (k+k)) (h : offset k (z.stored e) i j ≠ 0) :
    Pass.axes e F α i ↔ Pass.axes e F α j := by
  cases i <;> cases j <;> try exact (h rfl).elim
  rename_i i j
  have r : z.stored e i j ≠ 0 := by simpa [offset,Frontier.pad] using h
  exact z.closed (z.aligned (i:=e.symm i) (j:=e.symm j) r) (Nat.zero_le _)

theorem overlay_alt (a : Alt G) (b : Alt M) : Alt (Trial.overlay G M) := by
  apply Trial.packed_alt
  rw [Trial.overlay_decode]
  exact alt_sum (Pending.decode_alt a) (pad_alt _ (alt_neg b))

theorem overlay_cancel (G : Square K m k) (M : Sq K m) :
    Trial.overlay (Trial.overlay G (-M)) M = G := by
  apply Small.decode_injective
  rw [Trial.overlay_decode,Trial.overlay_decode]
  have h : Frontier.pad (Fin (k+k)) (-M) = - Frontier.pad (Fin (k+k)) M := by
    ext i j; cases i <;> cases j <;> simp [Frontier.pad]
  rw [neg_neg,h,add_neg_cancel_right]

end
end FastLDMI.Tier.Visible
