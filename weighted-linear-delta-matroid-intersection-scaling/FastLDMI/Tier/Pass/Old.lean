import FastLDMI.Tier.Pass.Natural
import FastLDMI.Tier.Small.Cost

/-! # Large and marked passes precede all unmarked ordinary edits -/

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


def edit (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (G : Square K m k) :=
  applyList G (Stream.slice r e F α)

def edited (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) :=
  keep (idle t e D F) (edit r e F)

def middle (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (R : Matrix V V K) :=
  down (keep (live t e D F) (edit r e F)) k le_rfl (Focus.primary t r e F R)

theorem slots_disjoint (d : α ≠ β) :
    Disjoint ({left α,right α} : Finset _) {left β,right β} := by
  rw [Finset.disjoint_left]
  intro z a b
  simp only [mem_insert,mem_singleton] at a b
  rcases a with h|h <;> rcases b with k|k
  · exact d (left_inj (h.symm.trans k))
  · exact split_slots _ _ (h.symm.trans k)
  · exact split_slots _ _ (k.symm.trans h)
  exact d (right_inj (h.symm.trans k))

def axes (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) :=
  Trial.active (Trial.region e (F α)) {left α,right α}

def op (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) :=
  Trial.action e (F α) (left α) (right α)

theorem acts (g : Stream.Good (F α)) (e : V ≃ Fin m) : Trial.Acts (axes e F α) (op e F α) :=
  (Trial.localize e g).action (E:={left α,right α}) (by simp) (by simp)

theorem decoding (g : Stream.Good (F α)) (r : Axis V) (e : V ≃ Fin m) (G : Square K m k) :
    Pending.decode (edit r e F α G) = op e F α (Pending.decode G) :=
  Trial.tick_eq r e g _ _ G

theorem edit_commute (d : Regular t F) (r : Axis V) (e : V ≃ Fin m)
    (u : α ≠ β) (v : Disjoint (F α).item.scope (F β).item.scope) :
    Function.Commute (edit r e F α) (edit r e F β) := by
  have s : Trial.Separate (axes e F α) (axes e F β) :=
    Trial.separated (fun _ a b => Finset.disjoint_left.mp v a b) (slots_disjoint u)
  intro X
  apply Small.decode_injective
  simp only [decoding (d.good _)]
  exact commute (acts (d.good α) e) (acts (d.good β) e) s _

theorem body_down (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k) (h : n ≤ k)
    (G : Square K m k) :
    applyList G (body r e F n h) = down (edit r e F) n h G := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rw [body,Pending.apply_append,ih,down]
    rfl

theorem upper_down (t : Policy) (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    (h : n ≤ k) (G : Square K m k) :
    applyList G (Focus.upper t r e F n h) = down (keep (high t F) (edit r e F)) n h G := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rw [Focus.upper,Pending.apply_append,ih,down,Function.comp_apply]
    simp only [keep,high]
    split <;> rfl

theorem grouped (d : Regular t F) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (R : Matrix V V K) :
    Stream.result r e F R =
      down (edited t r e D F) k le_rfl (middle t r e D F R) := by
  rw [Stream.result,body_down,middle,Focus.primary,upper_down]
  exact three_down d e D (fun _ _ _ _ => edit_commute d r e) le_rfl _

end
end FastLDMI.Tier.Pass
