import FastLDMI.Tier.Visible.Offset

/-! # Move the principal pivot through the translated free pass -/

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

def padded (G : Square K m k) (M : Sq K m) := Pending.decode (Trial.overlay G M)

def later (z : Route.Locus t F) (e : V ≃ Fin m) (α : Fin k)
    (A : Grid (Fin m) (Fin (k+k)) K) :=
  Pass.op e F α (A-offset k (z.stored e)) + offset k (z.stored e)

def laterPass (z : Route.Locus t F) (e : V ≃ Fin m) (D : Finset (Fin m)) :=
  Pass.keep (idle t e D F) (later z e)

theorem later_eq (z : Route.Locus t F) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (h : n ≤ k) (G : Square K m k) :
    Pass.down (laterPass z e D) n h (padded G (z.stored e)) =
      padded (Pass.down (edited t r e D F) n h G) (z.stored e) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rw [Pass.down,Pass.down,Function.comp_apply,Function.comp_apply]
    rw [← ih]
    congr 1
    by_cases u : idle t e D F ⟨n,h⟩
    · rw [laterPass,edited,keep_true u,keep_true u,later,padded,padded,
        Trial.overlay_decode,Trial.overlay_decode,decoding (z.step _).good,offset,add_sub_cancel_right]
    rw [laterPass,edited,keep_false u,keep_false u]
    rfl

theorem later_acts (d : Regular t F) (z : Route.Locus t F)
    (e : V ≃ Fin m) (D : Finset (Fin m)) (h : n ≤ k) :
    Trial.Acts (fun i => i ∉ D.disjSum (mandatory F k))
      (Pass.down (laterPass z e D) n h) := by
  induction n with
  | zero =>
    rw [Pass.down,show (id : Grid (Fin m) (Fin (k+k)) K → _) = (fun A => A+0)
      from funext fun _ => (add_zero _).symm]
    exact .add fun i j h => (h rfl).elim
  | succ n ih =>
    rw [Pass.down]
    by_cases u : idle t e D F ⟨n,h⟩
    · rw [laterPass,keep_true u]
      have q := translated (Pass.acts (d.good ⟨n,h⟩) e) (aligned z e _)
      exact (q.widen (fun i a b => Pass.away d u i b a)).thenDo (ih _)
    rw [laterPass,keep_false u]
    exact ih _

def projection (z : Route.Locus t F) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (G : Square K m k) :=
  Frontier.core (padded (Pass.down (edited t r e D F) k le_rfl G) (z.stored e))

theorem transport (d : Regular t F) (u : Route.Candidate z r e R X D)
    (v : PivotResult (Trial.overlay (middle t r e D F R) (z.stored e)) (Trial.top F D) (true,G)) :
    Trial.Projection (Route.rootmap z e R) D
      (projection z r e D (Trial.overlay G (-z.stored e))) := by
  have p := Replay.pull u
  rw [u.matrix,grouped d r e D] at p
  let Y := Trial.overlay G (-z.stored e)
  have w := Trial.packed_pivot (v.swap rfl)
  have z₀ : Pivot (padded (middle t r e D F R) (z.stored e)) (D.disjSum (mandatory F k))
      (padded Y (z.stored e)) := by rw [padded,padded,overlay_cancel]; exact w
  have b := Pass.forward (later_acts d z e D le_rfl) (fun i a f => f a) z₀
  rw [later_eq z r,later_eq z r] at b
  have j := v.alternating (overlay_alt (middle_alt _ _ _ _ _ u.alt) (z.stored_alt e)) rfl
  exact Trial.projection p b (Pending.decode_alt (overlay_alt
    (down_alt _ _ _ _ _ (overlay_alt j (alt_neg (z.stored_alt e)))) (z.stored_alt e)))

end
end FastLDMI.Tier.Visible
