import WLMI.Language.Model

/-! # Uniform clocks without any correctness conditions -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open Model
variable {K X Y Z U : Type} [Field K] [DecidableEq K] {a b c n : ℕ}

def Ticks (p : Cmd K X Y) (a : ℕ) := ∀ x, (p.run x).2 ≤ a

namespace Ticks

theorem more {p : Cmd K X Y} (h : Ticks p a) (hab : a ≤ b) : Ticks p b :=
  fun x => (h x).trans hab

theorem build {f : X → Y} (p : Build K f a) : Ticks p.program a := fun x => (p.spec x).2

theorem atom {f : X → Y} {p : Atom K f} : Ticks (.atom p) 2 := fun _ => p.ticks_le

theorem seq {p : Cmd K X Y} {q : Cmd K Y Z} (hp : Ticks p a) (hq : Ticks q b) :
    Ticks (.seq p q) (a+b) := fun x => Nat.add_le_add (hp x) (hq _)

theorem pair {p : Cmd K X Y} {q : Cmd K X Z} (hp : Ticks p a) (hq : Ticks q b) :
    Ticks (.pair p q) (a+b+1) :=
  fun x => Nat.add_le_add_right (Nat.add_le_add (hp x) (hq x)) _

theorem branch {p : Cmd K X Bool} {q r : Cmd K X Y} (hp : Ticks p a)
    (hq : Ticks q b) (hr : Ticks r c) : Ticks (.branch p q r) (a+1+(b+c)) := by
  intro x
  simp only [Cmd.run,addCost]
  apply Nat.add_le_add (Nat.add_le_add_right (hp x) _)
  split
  · exact (hq x).trans (Nat.le_add_right _ _)
  · exact (hr x).trans (Nat.le_add_left _ _)

theorem option {p : Cmd K X (Option U)} {q : Cmd K X Y} {r : Cmd K (X × U) Y}
    (hp : Ticks p a) (hq : Ticks q b) (hr : Ticks r c) :
    Ticks (.option p q r) (a+2+(b+c)) := by
  intro x
  simp only [Cmd.run,addCost]
  apply Nat.add_le_add (Nat.add_le_add_right (hp x) _)
  split
  · exact (hq x).trans (Nat.le_add_right _ _)
  · exact (hr _).trans (Nat.le_add_left _ _)

theorem sum {p : Cmd K X (U ⊕ Z)} {q : Cmd K (X × U) Y} {r : Cmd K (X × Z) Y}
    (hp : Ticks p a) (hq : Ticks q b) (hr : Ticks r c) :
    Ticks (.sum p q r) (a+2+(b+c)) := by
  intro x
  simp only [Cmd.run,addCost]
  apply Nat.add_le_add (Nat.add_le_add_right (hp x) _)
  split
  · exact (hq _).trans (Nat.le_add_right _ _)
  · exact (hr _).trans (Nat.le_add_left _ _)

theorem alarm {p : Cmd K X Y} : Ticks (.alarm n p) (5+3*n) :=
  fun _ => Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right _ _)) _

theorem loop {f : Y → (Y ⊕ Z) × ℕ} (h : ∀ y, (f y).2 ≤ a) (n : ℕ) (y : Y) :
    (loopRun f n y).2 ≤ 1+n*(a+3) := by
  induction n generalizing y with
  | zero => simp [loopRun]
  | succ n ih =>
    rw [loopRun,Nat.succ_mul]
    simp only [addCost]
    have := h y
    split
    · rename_i z _
      have := ih z
      omega
    · omega

theorem repeatUntil {p : Cmd K X Y} {q : Cmd K (X × Y) (Y ⊕ Z)}
    (hp : Ticks p a) (hq : Ticks q b) :
    Ticks (.repeatUntil n p q) (a+1+(1+n*(b+3))) := by
  intro x
  simp only [Cmd.run,addCost]
  exact Nat.add_le_add (Nat.add_le_add_right (hp x) _) (loop (fun y => hq (x,y)) _ _)

theorem steps {f : Y → (Z × Y) × ℕ} (h : ∀ y, (f y).2 ≤ a) (n : ℕ) (y : Y) :
    (streamRun f n y).2 ≤ 1+n*(a+3) := by
  induction n generalizing y with
  | zero => simp [streamRun]
  | succ n ih =>
    rw [streamRun,Nat.succ_mul]
    simp only
    have := h y
    have := ih (f y).1.2
    omega

theorem stream {p : Cmd K X Y} {q : Cmd K (X × Y) (Z × Y)}
    (hp : Ticks p a) (hq : Ticks q b) :
    Ticks (.stream n p q) (a+1+(1+n*(b+3))) := by
  intro x
  simp only [Cmd.run,addCost]
  exact Nat.add_le_add (Nat.add_le_add_right (hp x) _) (steps (fun y => hq (x,y)) _ _)

theorem visits {f : Fin n → Y → Y × ℕ} (h : ∀ i y, (f i y).2 ≤ a)
    (l : List (Fin n)) (y : Y × ℕ) :
    (foldRun f y l).2 ≤ y.2+l.length*(a+3) := by
  induction l with
  | nil => simp [foldRun]
  | cons i l ih =>
    have := h i (foldRun f y l).1
    change (foldRun f y l).2 + 3 + (f i (foldRun f y l).1).2 ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem fold {p : Cmd K X Y} {q : Cmd K (X × Fin n × Y) Y}
    (hp : Ticks p a) (hq : Ticks q b) :
    Ticks (.fold n p q) (1+(a+n*(b+3))) := by
  intro x
  simp only [Cmd.run,addCost]
  apply Nat.add_le_add_left
  apply le_trans (visits (fun i y => hq (x,i,y)) _ _)
  rw [List.length_finRange]
  exact Nat.add_le_add_right (hp x) _

theorem table {q : Cmd K (X × Fin n) Y} (hq : Ticks q b) :
    Ticks (.table n q) (1+n*(b+3)) := by
  intro x
  simp only [Cmd.run,tableRun]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin n, (b+3) := Finset.sum_le_sum fun i _ => Nat.add_le_add_right (hq (x,i)) _
    _ = _ := by simp

end Ticks
end WLMI.ThreadBits.Digits
