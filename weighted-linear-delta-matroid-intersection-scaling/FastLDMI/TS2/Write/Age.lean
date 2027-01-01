import FastLDMI.TS2.Write.Run

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Write

open Physical
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] {a n m l : ℕ} {s : Bool} {r i j b c : Fin a}
    {z y x : State a K} {E : Clock.Edits a K}

variable {R : Fin a → Value K}

variable {d : Fin n → Fin a} {V : Fin n → Value K}

variable {p : Package a K} {t : Fin l → Fin n} {U : Fin l → Fin n → Value K} {k : Fin l}

def update (d : Fin n → Fin a) (w : Fin n → ℕ) (i : Fin n) (l : Fin a → ℕ) := do
  let j ← read d i
  let v ← read w i
  put l j v

def heights (d : Fin n → Fin a) (w : Fin n → ℕ) (l : Fin a → ℕ) (L : List (Fin n)) :=
  roll L ref l (update d w)

theorem heights_on (h : Function.Injective d) (w : Fin n → ℕ) (l : Fin a → ℕ)
    {L : List (Fin n)} {i : Fin n} (u : i ∈ L) :
    (heights d w l L).val (d i) = w i := by
  induction L with
  | nil => simp at u
  | cons j L ih =>
    change Function.update (heights d w l L).val (d j) (w j) (d i) = _
    by_cases b : i = j
    · rw [b,Function.update_self]
    rw [Function.update_of_ne (h.ne b)]
    exact ih ((List.mem_cons.mp u).resolve_left b)

theorem heights_off (w : Fin n → ℕ) (l : Fin a → ℕ)
    (L : List (Fin n)) (i : Fin a) (h : ∀ j, d j ≠ i) :
    (heights d w l L).val i = l i := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change Function.update (heights d w l L).val (d j) (w j) i = _
    rw [Function.update_of_ne (h j).symm]
    exact ih

def finish (d : Fin n → Fin a) (w : Fin n → ℕ) (p : Package a K) := do
  let y ← Pulse.fst p
  let h ← heights d w y.height (List.finRange n)
  let G ← ref y.grade
  let W ← ref y.pick
  let z ← ref (State.mk G h W)
  let E ← Pulse.snd p
  Pulse.join z E

theorem finish_time (d : Fin n → Fin a) (w : Fin n → ℕ) (p : Package a K) :
    (finish d w p).time ≤ 20+n*19 := by
  have h : (heights d w p.1.height (List.finRange n)).time ≤ 3+n*19 := by
    refine (roll_le _ _ _ (n:=1) (m:=12) (fun _ => le_rfl) (fun _ _ => le_rfl)).trans ?_
    rw [List.length_finRange]
  simp only [finish,bind_val,bind_time,Pulse.fst,Pulse.snd,ref_time,Pulse.join]
  omega

end Write

end
end FastLDMI.TS2
