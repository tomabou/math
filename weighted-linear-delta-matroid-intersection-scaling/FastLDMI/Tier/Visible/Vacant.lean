import FastLDMI.Tier.Visible.Sight

/-! # Probe slots are blank until their own unmarked update -/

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


def virgin (α : Fin k) (G : Square K m k) :=
  FreeAt (Pending.decode G) (right α)

theorem virgin.at (v : virgin α G) (i : Fin (GridSize m k)) : G (probe m α) i = 0 := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  exact v j

theorem virgin.kept (g : Regular t F) (r : Axis V) (e : V ≃ Fin m) (u : α ≠ β)
    (v : virgin α G) : virgin α (Pass.edit r e F β G) :=
  tick_free r e (g.good β) v (Ne.symm (split_slots _ _)) (fun q => u (right_inj q))

theorem virgin.down (g : Regular t F) (r : Axis V) (e : V ≃ Fin m)
    {P : Fin k → Prop} [DecidablePred P] (d : ¬P α)
    (h : n ≤ k) (v : virgin α G) :
    virgin α (Pass.down (Pass.keep P (Pass.edit r e F)) n h G) := by
  induction n generalizing G with
  | zero => exact v
  | succ n ih =>
    rw [Pass.down,Function.comp_apply]
    apply ih
    by_cases p : P ⟨n,h⟩
    · rw [keep_true p]
      exact v.kept g r e (by rintro rfl; contradiction)
    rw [keep_false p]
    exact v

theorem virgin.begin (g : Regular t F) (r : Axis V) (p : idle t e D F α)
    (R : Matrix V V K) : virgin α (middle t r e D F R) := by
  rw [middle,Focus.primary,upper_down]
  have v : virgin α (Stream.seed (k+k) e R).val := (seed_reserve k e R α α.isLt).2.2.2
  exact ((v.down g r e (P:=high t F) p.1 le_rfl).down g r e
    (P:=live t e D F) (fun q => p.2 q.2) le_rfl)

structure Ready (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (n : ℕ) (G L : Square K m k) : Prop where
  approx : Alt G
  full : Alt L
  visible : Rectangular.Matches (sight t e D F n) G L
  waiting : ∀ β : Fin k, β.val < n → idle t e D F β → virgin β L

omit [Fintype V] in
theorem Ready.skip (g : Ready t e D F (α.val+1) G L) (v : ¬idle t e D F α) :
    Ready t e D F α.val G L := by
  refine ⟨g.approx,g.full,?_,fun β x => g.waiting β (by omega)⟩
  intro i j d
  exact g.visible _ _ ((prev d).resolve_right (fun p => v p.1))

omit [Fintype V] in
theorem Ready.fresh (g : Ready t e D F (α.val+1) G L) (v : idle t e D F α) :
    Rectangular.Matches (sight t e D F α.val) (clear (probe m α) G).val L := by
  intro i j d
  have p := g.waiting α (Nat.lt_succ_self _) v
  rw [clear_val]
  split
  · rename_i h
    rcases h with rfl|rfl
    · exact (p.at _).symm
    rw [g.full.skew,p.at,neg_zero]
  rename_i h
  exact g.visible _ _ ((prev d).resolve_right (fun q => h q.2))

end
end FastLDMI.Tier.Visible
