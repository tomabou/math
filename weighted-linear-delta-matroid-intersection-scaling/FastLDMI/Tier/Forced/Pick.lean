import FastLDMI.Tier.Forced.Normalize

/-! # Priority to the proven old pivot, otherwise the deterministic minimum -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Forced
open Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}


def oldHub (e : V ≃ Fin m) (_ : Fin k) (s : Traverse.Entry V K) (_ : Fin m) := do
  let i ← ref s.origin
  let j ← ref e.toFun
  Pulse.read j i

variable [DecidableEq K]

def choose (pos : 0 < m) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (α : Fin k) (q : Fin m → ℤ) (x : Fin m → K) := do
  let i ← invoke (Adapt.pick pos q x (List.finRange m))
  Pass.visit true t r e D F (oldHub e) α i

omit [Fintype V] in
theorem choose_val (pos : 0 < m) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (α : Fin k) (q : Fin m → ℤ) (x : Fin m → K) :
    (choose pos t r e D F α q x).val =
      if idle t e D F α then e (F α).origin else (Adapt.pick pos q x (List.finRange m)).value := by
  simp [choose,Pass.visit_val,Pass.serves,oldHub,Pulse.read]

theorem choose_time (pos : 0 < m) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (α : Fin k) (q : Fin m → ℤ) (x : Fin m → K) :
    (choose pos t r e D F α q x).time ≤ 80+m*63 := by
  rw [choose,bind_time,invoke_time,Adapt.pick_cost,List.length_finRange]
  have u := Pass.visit_time true t r e D F (oldHub e) α
    (invoke (Adapt.pick pos q x (List.finRange m))).val
  simp only [Pass.visitFee,axis_length r e,oldHub,bind_time,ref_time,Pulse.read] at u
  split at u <;> omega

theorem History.pick (h : History z e D W o α.val) (d : Regular t F)
    (a : Trial.Answers e F X D W) (q : Route.Candidate z r e R X D) (pos : 0 < m) :
    let x := Adapt.travel o.step (W α) α.val
    let i := (choose pos t r e D F α o.final x).val
    Pivots o.final x i ∧ (idle t e D F α → i = e (F α).origin) := by
  dsimp only
  rw [choose_val]
  split
  next v => exact ⟨h.choice a d v q,fun _ => rfl⟩
  next v => exact ⟨Adapt.pick_pivots _ _ (h.done.input_ne (q.tests.nonzero a) _),
    fun p => (v p).elim⟩

end
end FastLDMI.Tier.Forced
