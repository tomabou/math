import GMP.Reduction.Array.CheckCounts

/-!
# Conditional scatter of scalar membership flags

The source of a mark can be a sorted label, an original endpoint, or a
label obtained in the lift of a solution. Collisions are harmless because
all writes store the same scalar.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

abbrev Flag := ℕ → Run Bool

def setWhen (accept : Flag) (address : Digit) (i : ℕ) (a : Array ℕ) : Run (Array ℕ) :=
  branch (accept i)
    (fun _ => Cost.bind (address i) fun j => Cost.write a j 1)
    (fun _ => ret a)

def mark (n m : ℕ) (accept : Flag) (address : Digit) :=
  Cost.bind (alloc n 0) fun a => loop m (setWhen accept address) a

/-- Membership uses a single designated scalar value. -/
structure Mask (n : ℕ) (p : ℕ → Prop) (a : Array ℕ) : Prop where
  size : a.size = n
  mem : ∀ j < n, load a j = 1 ↔ p j

def Hit (accept : Flag) (address : Digit) (m j : ℕ) :=
  ∃ i < m, (accept i).1 = true ∧ (address i).1 = j

variable {n m c : ℕ} {accept : Flag} {address : Digit}

theorem Mask.congr {p q : ℕ → Prop} {a : Array ℕ} (h : Mask n p a)
    (eq : ∀ j < n, p j ↔ q j) : Mask n q a :=
  ⟨h.size,fun j hj => (h.mem j hj).trans (eq j hj)⟩

theorem hit_succ (accept : Flag) (address : Digit) (i j : ℕ) :
    Hit accept address (i+1) j ↔
    ((accept i).1 = true ∧ (address i).1 = j) ∨ Hit accept address i j := by
  constructor
  · rintro ⟨k,hk,h⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
    · exact .inr ⟨k,lt,h⟩
    · exact .inl h
  · rintro (h|⟨k,hk,h⟩)
    · exact ⟨i,by omega,h⟩
    · exact ⟨k,by omega,h⟩

theorem setWhen_spec {i : ℕ} {a : Array ℕ} (h : Mask n (Hit accept address i) a)
    (cost : (accept i).2 + (address i).2 ≤ c) :
    Mask n (Hit accept address (i+1)) (setWhen accept address i a).1 ∧
      (setWhen accept address i a).2 ≤ c+3 := by
  unfold setWhen branch
  cases he : (accept i).1 with
  | false =>
    simp only [Bool.false_eq_true,ite_false,ret,Nat.add_zero]
    refine ⟨⟨h.size,?_⟩,by omega⟩
    intro j hj
    rw [h.mem _ hj,hit_succ,he]
    simp
  | true =>
    simp only [ite_true,Cost.bind,Cost.write]
    refine ⟨⟨Array.size_setIfInBounds.trans h.size,?_⟩,by omega⟩
    intro j hj
    rw [hit_succ,he,← h.mem _ hj,load,Array.getElem?_setIfInBounds]
    by_cases eq : (address i).1 = j
    · simp [eq,h.size,hj]
    · simp [eq,load]

theorem mark_spec (bound : ∀ i < m, (accept i).2 + (address i).2 ≤ c) :
    Mask n (Hit accept address m) (mark n m accept address).1 ∧
    (mark n m accept address).2 ≤ 3+3*n+m*(c+5) := by
  have init : Mask n (Hit accept address 0) (Array.replicate n 0) :=
    ⟨Array.size_replicate,by simp [load_replicate,Hit]⟩
  obtain ⟨good,cost⟩ := loop_bound (c := c+3)
    (body := setWhen accept address) (n := m)
    (fun i => Mask n (Hit accept address i)) init
    (fun i hi _ h => setWhen_spec h (bound i hi))
  rw [show c+3+2 = c+5 by omega] at cost
  exact ⟨good,by simp only [mark,Cost.bind,alloc]; omega⟩

section Syntax

variable {F E X S : Type} [Field F] [DecidableEq F]

def ReadFlag (F : Type) [Field F] [DecidableEq F] (p : E → Flag) :=
  Expr F (fun w : E × ℕ => p w.1 w.2)

theorem ReadFlag.focus {p : E → Flag} {g : X → E}
    (h : ReadFlag F p) (v : View F g) : ReadFlag F (fun x => p (g x)) :=
  Expr.input (.pair (.comp (.fst .arg) v) (.snd .arg)) h

theorem branchKeep {b : X → Run Bool} {e : X → E} {y z : X → Run S}
    (hb : Expr F b) (hy : Checked F (fun x => keep (e x) (y x)))
    (hz : Checked F (fun x => keep (e x) (z x))) :
    Checked F (fun x => keep (e x) (branch (b x) (fun _ => y x) (fun _ => z x))) := by
  have eq : (fun x => keep (e x) (branch (b x) (fun _ => y x) (fun _ => z x))) =
      fun x => branch (b x) (fun _ => keep (e x) (y x)) (fun _ => keep (e x) (z x)) := by
    funext x
    unfold branch
    cases (b x).1 <;> rfl
  rw [eq]
  exact .branch hb hy hz

variable {flag : E → Flag} {addr : E → Digit}

theorem checkedSetWhen (hf : ReadFlag F flag) (ha : ReadDigit F addr) :
    Checked F (fun z : ℕ × E × Array ℕ => keep z.2.1
      (setWhen (flag z.2.1) (addr z.2.1) z.1 z.2.2)) := by
  unfold setWhen
  apply branchKeep
  · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hf
  · apply letKeep
    · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) ha
    exact editKeep (.comp .fst .snd) (.snd .arg) (.lit .index 1)
  · exact .value .snd

theorem checkedMark {n m : E → ℕ} (hn : View F n) (hm : View F m)
    (hf : ReadFlag F flag) (ha : ReadDigit F addr) :
    Checked F (fun x => keep x (mark (n x) (m x) (flag x) (addr x))) := by
  have run := checkedLoop (body := fun i e => setWhen (flag e) (addr e) i) hm
    (checkedSetWhen hf ha)
  exact Checked.pipe (Checked.extend .index hn (.lit .index 0)) run

end Syntax
end GMP.Reduction.ArrayCode
