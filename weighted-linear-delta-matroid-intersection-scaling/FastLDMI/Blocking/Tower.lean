import FastLDMI.Blocking.Refresh

/-!
The alternating central table and the odd fixed pairs share the same
tower of rectangles. Every layer has its own index width. All rectangles
in one execution have the same number of pending rank-one terms.
-/

namespace FastLDMI.Blocking.Root
open MM

inductive Shape : ℕ → Type where
  | base (n : ℕ) : Shape n
  | step {m : ℕ} (s : Shape m) (n : ℕ) : Shape n

namespace Shape

def size : {n : ℕ} → Shape n → ℕ
  | _,.base n => n+1
  | _,.step s n => s.size+(n+1)

def height : {n : ℕ} → Shape n → ℕ
  | _,.base _ => 1
  | _,.step s _ => s.height + 1

def Labels : {n : ℕ} → Shape n → Type
  | _,.base _ => Unit
  | _,@step m s _ => s.Labels × Colours m

def Path : {n : ℕ} → Shape n → Type
  | _,.base _ => Unit
  | _,@step m s _ => s.Path × Duo m

def lights : {n : ℕ} → (s : Shape n) → s.Labels → ℕ
  | _,.base _,_ => 0
  | _,.step s _,c => lights s c.1 + colours (List.finRange _) c.2

def demand {n : ℕ} (s : Shape n) : Option s.Path → ℕ
  | none => 1
  | some _ => s.height

theorem width {n : ℕ} (s : Shape n) : n+1 ≤ s.size := by
  cases s <;> simp [size]

theorem positive {n : ℕ} (s : Shape n) : 1 ≤ s.size :=
  Nat.le_trans (Nat.succ_pos _) s.width

theorem lights_le {n : ℕ} (s : Shape n) (c : s.Labels) : s.lights c + (n+1) ≤ s.size := by
  induction s with
  | base n => simp [lights,size]
  | @step m s n ih =>
    change s.lights c.1 + colours (List.finRange m) c.2 + (n+1) ≤ s.size + (n+1)
    have h := colours_le (List.finRange m) c.2
    rw [List.length_finRange] at h
    have := ih c.1
    omega

end Shape

inductive Deck (K : Type) (k : ℕ) : {n : ℕ} → Shape n → Type where
  | base {n : ℕ} (live : Flags n) : Deck K k (.base n)
  | step {m n : ℕ} {s : Shape m} (d : Deck K k s)
      (b : Buffer K m n k) (t : Tails m n) (live : Flags n) : Deck K k (.step s n)

namespace Deck

variable {K : Type} [Field K] {k m n : ℕ} {s : Shape n}

def flags : {n : ℕ} → {s : Shape n} → Deck K k s → Flags n
  | _,_,.base a => a
  | _,_,.step _ _ _ a => a

def reach : {n : ℕ} → {s : Shape n} → Deck K k s → Reach (Fin n)
  | _,_,.base a => Reach.start (fun i => a i)
  | _,_,.step d b _ _ => d.reach.push (Buffer.value b)

def Valid : {n : ℕ} → {s : Shape n} → Deck K k s → Prop
  | _,_,.base _ => True
  | _,_,.step d b t a => d.Valid ∧
      (∀ j, Ready (List.finRange _) d.reach (Buffer.value b) j (t j)) ∧
      (∀ j, a j = !(t j).isEmpty)

def Sound : {n : ℕ} → {s : Shape n} → Deck K k s → s.Labels → Prop
  | _,_,.base _,_ => True
  | _,_,.step d _ _ _,c => d.Sound c.1 ∧ d.reach.Sound c.2

def Chosen : {n : ℕ} → {s : Shape n} → Deck K k s → s.Labels → Duo n → s.Path → Prop
  | _,_,.base a,_,u,_ => a u.1 ∧ a u.2 ∧ u.1 ≠ u.2
  | _,_,.step d b _ _,c,u,a =>
      d.Chosen c.1 a.2 a.1 ∧
      Pick d.flags c.2 (pairAt (Buffer.value b) u.1 u.2) (List.finRange _) a.2.1 a.2.2

theorem Valid.live {d : Deck K k s} (h : d.Valid) (i : Fin n) :
    d.reach.live i ↔ d.flags i := by
  cases d with
  | base a => rfl
  | step d b t a =>
    have r := (h.2.1 i).live_iff (by simp)
    change _ ↔ a i
    rw [h.2.2 i]
    simpa using r

theorem Chosen.link {d : Deck K k s} {c : s.Labels} {u : Duo n} {a : s.Path}
    (h : d.Chosen c u a) : d.reach.apart u.1 u.2 := by
  induction d with
  | base l => exact h
  | @step m n s d b t l ih =>
    exact ⟨a.2.1,a.2.2,ih h.1,h.2.independent⟩

end Deck
end FastLDMI.Blocking.Root
