import FastLDMI.Tier.Visible.Bounds

/-! # Partial replay at a free event and its metered neighborhood -/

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


variable [DecidableEq K]

def reveal (F : Jobs V K k) (e : V ≃ Fin m) (D : Finset (Fin m))
    (i : Fin k) (s : Traverse.Entry V K) (G : Square K m k) := do
  let u ← other k i
  let v ← other m u
  let A ← clear v G
  Small.quiet e s u (neighbor F D s) A

theorem reveal_val (F : Jobs V K k) (e : V ≃ Fin m) (D : Finset (Fin m))
    (i : Fin k) (s : Traverse.Entry V K) (G : Square K m k) :
    (reveal F e D i s G).val =
      (Small.quiet e s (right i) (neighbor F D s) (clear (probe m i) G).val).val := by
  rw [reveal,bind_val,bind_val,bind_val,show (other k i).val = right i from rfl,
    show (other m (right i)).val = probe m i from rfl]

theorem Ready.step (z : Ready t e D F (α.val+1) G L) (g : Regular t F)
    (r : Axis V) (u : idle t e D F α) :
    Ready t e D F α.val (reveal F e D α (F α) G).val (Pass.edit r e F α L) := by
  rw [reveal_val,Pass.edit,Stream.slice]
  refine ⟨Small.quiet_alt r e (g.good α) _ _ (clear_alt _ z.approx),result_alt z.full _,?_,?_⟩
  · exact Small.quiet_eq r e (g.good α) (g.plain α u.1) _ _ z.full
      (symmetric ..) (neighbor_needed g u) (z.fresh u)
  intro β y v
  exact (z.waiting β (by omega) v).kept g r e (by omega)

def rate (D : Finset (Fin m)) (F : Jobs V K k) (H : ℕ) (α : Fin k) :=
  41+GridSize m k*74 + Small.quietFee m (k+k) (F α).item.scope.card 100
    (D.card+(mandatory F k).card+H)

omit [Fintype V] in
theorem reveal_time (g : Stream.Good (F α)) (b : covered F H)
    (e : V ≃ Fin m) (D : Finset (Fin m)) (G : Square K m k) :
    (reveal F e D α (F α) G).time ≤ rate D F H α := by
  have h := Small.quiet_time e (right α) (clear (probe m α) G).val g
    (neighbor_time F D (F α)) (neighbor_card b D (F α))
  have w := clear_time (probe m α) G
  rw [reveal,bind_time,show (other k α).val = right α from rfl,bind_time,
    show (other m (right α)).val = probe m α from rfl,bind_time,
    show (other m (right α)).time = 5 from rfl,show (other k α).time = 5 from rfl,rate]
  unfold GridSize
  omega

end
end FastLDMI.Tier.Visible
