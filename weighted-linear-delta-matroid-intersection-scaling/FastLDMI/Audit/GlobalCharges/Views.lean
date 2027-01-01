import FastLDMI.Audit.GlobalCharges.Columns

/-! # Three specifications served by one paid tabulation

The shots and the key rows are already stored by `leaf`. Its output
represents the remaining corrections symbolically. The denotational
formula `meaning` below is not a routine for executing those corrections.
The metered routine that applies a whole block is `Delivery.applyBlock`. -/

namespace FastLDMI.Audit.GlobalCharges
open LDMI Pulse Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2400

variable {V W A B K : Type}

open Matrix Delivery Finder.Heavy
open scoped Matrix

variable (w : Axis W) (s : Stage V K) (X : Matrix V W K)
  (u : W → Signal V K)


theorem no_repetition : ((columns w s X).map Prod.fst).Nodup :=
  (column_order w s X).symm ▸ w.nodup

theorem signal_matches (j : W) (p : Pulse (Signal V K)) (a : (j,p) ∈ columns w s X) :
    (evaluate w s X).val j = p.val := by
  rw [(column_heads _ _ _ _ _).mp a,column_value]

theorem lift_view (d : Band V K) :
    (send w (evaluate w s X).val d).val = s.lift X d := rfl

variable [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
  [DecidableEq W] [Fintype W]

theorem emitted :
    (shots w s (evaluate w s X).val).val = s.emit X := by
  rw [shots_at]
  rfl

theorem projected :
    (leaf w s X).val.2 = s.emit X := emitted w s X

theorem sparse_at (i : V) (j : W) :
    (leaf w s X).val.1 i j = if i ∈ s.keys then ((evaluate w s X).val j).1 i else X i j :=
  fill_at _ _ _ _ _ _

def meaning (s : Stage V K) (r : Matrix V W K × List (Shot V W K)) (i : V) (j : W) :=
  if i ∈ s.keys then r.1 i j
  else if i ∈ s.active then r.1 i j + Shear.effects (r.2.map (term s.active)) j i
  else r.1 i j

theorem image_view (i : V) (j : W) :
    meaning s (leaf w s X).val i j = s.image X i j := by
  rw [meaning,sparse_at,column_value,projected,Stage.image,Matrix.of_apply]
  by_cases e : i ∈ s.keys <;> simp only [e,if_true,if_false]

theorem act_view (i : V) (j : W) :
    meaning s (leaf w s X).val i j = Feed.act s (X.col j) i := by
  rw [image_view,← Feed.image_col]
  rfl

variable {v : Axis V} {T : MM.Seed}
    {M m d β γ R a : ℕ} {H : List Tag} {l : Pack V K} {S : Finset ℕ} {Y : Finset V}

/-- The extensional pointwise actions of all stages are returned by
the original drive with its actual price. In particular, the statement
does not charge a separate call to `act` or `meaning`. -/
theorem block_columns (cfg : Config T K v w M m β γ R S) (menu : Menu S H)
    (ok : Suitable M R γ S l)
    (h : l.length ≤ 2^d) (size : mass l ≤ a) (limit : Y.card ≤ a) (q : Confined l Y) :
    (applyBlock T v w M m d H l Y X).Ensures
      (fun Z => ∀ j, Z.col j = Feed.advance l (X.col j))
      (price β γ R S M a m Y.card d l+16) := by
  obtain ⟨b,c⟩ := applyBlock_ok cfg ok menu h size limit q X
  refine ⟨fun j => ?_,c⟩
  rw [b,Feed.result_col]

end
end FastLDMI.Audit.GlobalCharges
