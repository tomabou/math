import FastLDMI.Tier.Pass.Run

/-! # Run all marked small branches with in-place sparse fan updates -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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

def onMark (e : V ≃ Fin m) (i : Fin k) (s : Traverse.Entry V K) (A : Square K m k) := do
  let w ← other k i
  Small.busy e s w A

def mark (t : Policy) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (F : Jobs V K k) :=
  run false t r e D F (onMark e)

def busyRate (e : V ≃ Fin m) (F : Jobs V K k) (i : Fin k) :=
  6+Small.busyFee (k+k) e (F i)

theorem mark_spec (d : Regular t F) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (g : Alt G) :
    (mark t r e D F G).val = down (keep (live t e D F) (edit r e F)) k le_rfl G ∧
      (mark t r e D F G).time ≤ fee r.len (live t e D F) (busyRate e F) := by
  have u := run_spec false t r e D F (onMark e)
    (fun _ A B => A = B ∧ Alt B) (edit r e F) (busyRate e F)
    (P:=live t e D F) (fun i => by simp [serves]) (fun _ _ _ _ h => h)
    (by
      rintro i A B h ⟨rfl,a⟩
      refine ⟨⟨?_,result_alt a _⟩,?_⟩
      · rw [onMark,bind_val,show (other k i).val = right i from rfl,edit,Stream.slice]
        exact Small.busy_eq r e (d.good i) (d.plain i h.1) (left i) (right i) a
      rw [onMark,bind_time,show (other k i).val = right i from rfl,
        show (other k i).time = 5 from rfl,busyRate]
      exact Nat.add_le_add_left (Small.busy_time _ _ _ _) _)
    G G ⟨rfl,g⟩
  exact ⟨u.1.1,u.2⟩

theorem mark_exact (d : Regular t F) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) {R : Matrix V V K} (g : Alt R) :
    (mark t r e D F (Focus.primary t r e F R)).val = middle t r e D F R :=
  (mark_spec d r e D (result_alt (seed_alt _ e g) _)).1

end
end FastLDMI.Tier.Pass
