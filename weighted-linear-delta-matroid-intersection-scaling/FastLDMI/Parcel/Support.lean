import FastLDMI.Parcel.Panel

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Parcel
open Shear Pulse Batched Redo
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {R : Fin m → W} {J : Fin a → V} {Y : Fin k → Term V W K}
  {M : MM.Mat K m a} {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}

def bill (x y p : ℤ) : ℕ := if x ≤ p ∧ p ≤ y then 1 else 0

def InRange (q : V → ℤ) (δ : V → K) (x y : ℤ) :=
  ∀ j, δ j ≠ 0 → x ≤ q j ∧ q j ≤ y

inductive Spread (q : V → ℤ) : List (Term V W K) → (ℤ → ℕ) → Prop
  | nil : Spread q [] (fun _ => 0)
  | cons {u L f x y} (r : InRange q u.2 x y) (t : Spread q L f) :
      Spread q (u::L) (fun p => bill x y p + f p)

variable [DecidableEq K]

def intersects (l : List V) (δ : V → K) := l.any (fun i => decide (δ i ≠ 0))

theorem intersects_true : intersects l δ ↔ ∃ i ∈ l, δ i ≠ 0 := by
  simp [intersects]

def touch (l : List V) (δ : V → K) :=
  roll l (fun i => do
    let a ← read δ i
    let g ← fzero a
    neg g) false either

theorem touch_val (l : List V) (δ : V → K) : (touch l δ).val = intersects l δ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (either (neg (fzero (δ i)).val).val (touch l δ).val).val = _
    apply Bool.eq_iff_iff.mpr
    rw [either_val,neg_val,ih,intersects_true,intersects_true]
    simp [fzero]

theorem touch_le (l : List V) (δ : V → K) :
    (touch l δ).time ≤ 3+l.length*22 := by
  apply roll_le (n:=10) (m:=6)
  · intro i
    simp only [bind_time,Pulse.read,fzero,Pulse.neg,test_time,ref_time,ite_self]
    decide
  intro a b;cases a <;> decide +revert

def screen (l : List V) (u : Term V W K) (L : List (Term V W K)) := do
  let δ ← snd u
  let a ← touch l δ
  test a (fun _ => Pulse.cons u L) (fun _ => ref L)

def select (l : List V) (L : List (Term V W K)) := roll L ref [] (screen l)

theorem select_cons (l : List V) (u : Term V W K) (L : List (Term V W K)) :
    (select l (u::L)).val = if intersects l u.2 then u::(select l L).val else (select l L).val := by
  change (screen l u (select l L).val).val = _
  simp only [screen,bind_val,snd,touch_val,test_val,Pulse.cons,ref_val]

theorem select_effect (l : List V) (L : List (Term V W K)) (i : W) (e : j ∈ l) :
    effects (select l L).val i j = effects L i j := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [select_cons,effects_cons,add_apply]
    split
    · rw [effects_cons,add_apply,ih]
    next h =>
      have t : u.2 j = 0 := by by_contra a; exact h (intersects_true.mpr ⟨j,e,a⟩)
      simp [piece,t,ih]

theorem select_le (l : List V) (L : List (Term V W K)) :
    (select l L).time ≤ 3+L.length*(1+(22+l.length*22)+6) := by
  apply roll_le (n:=1) (m:=22+l.length*22) _ _ _ (fun _ => le_rfl)
  intro u L
  simp only [screen,bind_time,snd,test_time,ref_time,Pulse.cons]
  have := touch_le l u.2
  split <;> omega


end
end FastLDMI.Parcel
