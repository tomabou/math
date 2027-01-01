import FastLDMI.Pulse.Rule

/-!
# Consuming lists from the left, with a mutable accumulator

The cons case pays for the tag, the item and the remaining list,
as well as evaluating the step and binding the result.
-/
namespace FastLDMI.Pulse
variable {A V : Type} {n : ℕ}

def walk (p : A → V → Pulse A) : A → List V → Pulse A
  | x, [] => do
    let _ ← ref false
    ref x
  | x, i::l => do
    let _ ← ref true
    let j ← ref i
    let _ ← ref l
    let y ← p x j
    walk p y l

theorem walk_val (p : A → V → Pulse A) (x : A) (l : List V) :
    (walk p x l).val = l.foldl (fun a i => (p a i).val) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [walk,bind_val,ref_val,List.foldl_cons,ih]

theorem walk_le {p : A → V → Pulse A} (h : ∀ a i, (p a i).time ≤ n) (x : A) (l : List V) :
    (walk p x l).time ≤ 3+l.length*(n+7) := by
  induction l generalizing x with
  | nil => simp [walk]
  | cons i l ih =>
    simp only [walk,bind_time,ref_time,ref_val,List.length_cons,Nat.succ_mul]
    have := h x i; have := ih (p x i).val; omega

variable [DecidableEq V]
def edit (l : List V) (x : V → A) (p : V → A → Pulse A) := walk (fun a i => do
    let y ← read a i
    let z ← p i y
    put a i z) x l

theorem edit_le {p : V → A → Pulse A} (h : ∀ i a, (p i a).time ≤ n) (l : List V) (x : V → A) :
    (edit l x p).time ≤ 3+l.length*(n+16) := by
  unfold edit
  apply walk_le (n:=n+9)
  intro a i; simp only [bind_time,read,put]
  have := h i (a i); omega

theorem edit_val {l : List V} (d : l.Nodup) (x : V → A) (p : V → A → Pulse A) (j : V) :
    (edit l x p).val j = if j ∈ l then (p j (x j)).val else x j := by
  induction l generalizing x with
  | nil => simp [edit,walk_val]
  | cons i l ih =>
    obtain ⟨n,b⟩ := List.nodup_cons.mp d
    change (edit l (Function.update x i (p i (x i)).val) p).val j = _
    rw [ih b]
    by_cases e : j = i
    · subst j; simp [n]
    · simp [Function.update_of_ne e,e]
end FastLDMI.Pulse
