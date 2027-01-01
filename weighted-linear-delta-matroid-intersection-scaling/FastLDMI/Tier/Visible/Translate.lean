import FastLDMI.Tier.Visible.OffsetPass

/-! # Selecting and translating the mandatory principal grid -/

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

def film (n : ℕ) (M : Sq K m) :=
  (Frontier.pad (Fin n) (-M)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem seed_film (n : ℕ) (e : V ≃ Fin m) (R : Matrix V V K) :
    (Stream.seed n e R).val = film n (Stream.root e R) := by
  apply Small.decode_injective
  rw [seed_decode]
  ext; simp [film,Pending.decode]

theorem add_film (A : Sq K (m+n)) (M : Sq K m) : A + film n M = Trial.overlay A M := rfl

theorem sub_film (A : Sq K (m+n)) (M : Sq K m) : A - film n M = Trial.overlay A (-M) := by
  have h : Frontier.pad (Fin n) (-M) = - Frontier.pad (Fin n) M := by
    ext i j; cases i <;> cases j <;> simp [Frontier.pad]
  rw [sub_eq_add_neg,film,h,Trial.overlay,neg_neg]
  ext; simp

theorem core_film (n : ℕ) (M : Sq K m) : (Trial.upperLeft (film n M)).val = -M := by
  rw [Trial.upperLeft_val]
  have h : Pending.decode (film n M) = Frontier.pad (Fin n) (-M) := by
    ext; simp [film,Pending.decode]
  rw [h]
  rfl

theorem projected (z : Route.Locus t F) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (G : Square K m k) :
    projection z r e D G = ideal t r e D F G + -z.stored e := by
  rw [projection,padded,Trial.overlay_decode]
  rfl

omit [Fintype V] in
theorem Ready.plus (a : Ready t e D F 0 G L) (b : Alt M) :
    Ready t e D F 0 (Trial.overlay G M) (Trial.overlay L M) :=
  ⟨overlay_alt a.approx b,overlay_alt a.full b,
    fun i j d => by simp only [Trial.overlay,Matrix.add_apply,a.visible i j d],by intro i u; omega⟩

theorem decision (d : Regular t F) (u : Route.Candidate z r e R X D) {v : Bool × Square K m k}
    (w : PivotResult (Trial.overlay (middle t r e D F R) (z.stored e)) (Trial.top F D) v) :
    Alt (Trial.overlay v.2 (-z.stored e)) ∧
      Trial.Projection (Route.rootmap z e R) D
        (ideal t r e D F (Trial.overlay v.2 (-z.stored e)) + -z.stored e) := by
  have p := Replay.pull u
  rw [u.matrix,grouped d r e D] at p
  have h := (p.regular D).mpr u.showAt
  change Reg (padded (Pass.down (edited t r e D F) k le_rfl
    (middle t r e D F R)) (z.stored e)) _ at h
  rw [← later_eq,Pass.preserve_reg (later_acts d z e D le_rfl) (fun i a f => f a)] at h
  have a := w.regular.mpr (Trial.packed_reg.mpr h)
  refine ⟨overlay_alt (w.alternating
    (overlay_alt (middle_alt _ _ _ _ _ u.alt) (z.stored_alt e)) a) (alt_neg (z.stored_alt e)),?_⟩
  rw [← projected]
  exact transport d u (by rw [← a]; exact w)

end
end FastLDMI.Tier.Visible
