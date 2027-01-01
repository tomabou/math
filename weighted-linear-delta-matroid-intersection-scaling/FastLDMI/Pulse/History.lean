import FastLDMI.Pulse.Steps
import FastLDMI.Redo.Pack

/-!
# Building a chronological table of immutable rows

The outer table is overwritten in place. Each new row takes one
reference to the previous row as input. A row must not be changed after
publication.
-/
namespace FastLDMI.Pulse
open Redo
variable {k n : ℕ} {A : Type} (x : A) (p : Fin k → A → Pulse A)

def publish (i : Fin k) (b : Fin (k+1) → A) := do
  let a ← read b i.castSucc
  let y ← p i a
  let _ ← plus i.val 1
  put b i.succ y

def history := do
  let b ← tab (slots (k+1)) (fun _ => ref x)
  steps b (publish p) k le_rfl

theorem history_le (u : ∀ i a, (p i a).time ≤ n) :
    (history x p).time ≤ 14+k*(n+28) := by
  have h (i : Fin k) (b : Fin (k+1) → A) : (publish p i b).time ≤ n+13 := by
    simp only [publish,bind_time,Pulse.read,plus,put]
    have := u i (b i.castSucc); omega
  have v := tab_le (slots (k+1)) (p:=fun _ => ref x) (n:=1) (fun _ => le_rfl)
  rw [slots_len] at v
  rw [history,bind_time]
  have e := steps_le (tab (slots (k+1)) (fun _ => ref x)).val h (le_refl k)
  simp only [Nat.mul_add] at e ⊢
  omega

theorem history_val {g : Fin (k+1) → A} (b : x = g 0)
    (h : ∀ i : Fin k, (p i (g i.castSucc)).val = g i.succ) :
    (history x p).val = g := by
  let R := fun (n : ℕ) (r : Fin (k+1) → A) => ∀ j, j.val ≤ n → r j = g j
  have a : R 0 (fun _ => x) := by
    intro j l; rw [show j = 0 from Fin.ext (Nat.eq_zero_of_le_zero l)]; exact b
  have e (i : Fin k) (r : Fin (k+1) → A) (v : R i.val r) :
      R (i.val+1) (publish p i r).val := by
    intro j l
    simp only [publish,bind_val,Pulse.read,put,v i.castSucc le_rfl,h]
    by_cases t : j = i.succ
    · subst j; exact Function.update_self ..
    rw [Function.update_of_ne t]
    have q : j.val ≠ i.val+1 := fun h => t (Fin.ext h)
    exact v j (by omega)
  apply funext
  exact fun j => steps_induction (fun _ => x) (publish p) R a e (le_refl k) j
    (Nat.le_of_lt_succ j.isLt)

end FastLDMI.Pulse
