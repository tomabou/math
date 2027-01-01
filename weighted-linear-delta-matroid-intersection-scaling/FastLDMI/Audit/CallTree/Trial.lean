import FastLDMI.Audit.CallTree.BasicExact

/-! # Width computation at each of the three scales -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


open Steps (number_dispatch number_dispatch_eq runProg)
variable (E)

def initialCheck : Log E :=
  instructions E [.load,.load,.tag,.branch,.store]

def lowCheck : Log E :=
  instructions E [.load,.load,.tag,.branch,.load,.tag,.branch,.store]

theorem initialCheck_eq : tally (initialCheck E) = Clock.fields 2 1 1 := rfl
theorem lowCheck_eq : tally (lowCheck E) = Clock.fields 3 1 2 := rfl

inductive Trial (z : Zone) (P : Mask m) : Trials E where
  | unit (x) (top : z.high = true) :
      Trial z P x x (runProg (Prog.unitStep m) P).value
        (initialCheck E ++ operations E (runProg (Prog.unitStep m) P))
  | small {x y d l} (low : z.high = false) (cap : z.cap = none)
      (a : Ask E P false none x y d l) :
      Trial z P x y d (lowCheck E ++ l)
  | medium {x v p L y d l} (low : z.high = false) (cap : z.cap = some L)
      (prep : E.call x (.prepare L) v p) (a : Ask E P false (some L) ⟨x.tree,v⟩ y d l) :
      Trial z P x y d (lowCheck E ++ issue prep ++ l)

variable {E} {d e : Fin m → ℕ}

theorem Trial.exists (h : E.Trial z P x y d a) :
    ∃ l, Trial E z P x y d l ∧ tally l = a := by
  cases h with
  | unit x top =>
    rw [←(number_dispatch (Prog.unitStep m) P).1]
    exact ⟨_,.unit x top,by rw [tally_append,tally_operations,number_dispatch_eq,initialCheck_eq]⟩
  | small low c g =>
    obtain ⟨_,s,rfl⟩ := Ask.exists g
    exact ⟨_,.small low c s,by rw [tally_append,lowCheck_eq]⟩
  | medium low c p g =>
    obtain ⟨_,s,rfl⟩ := Ask.exists g
    exact ⟨_,.medium low c p s,by rw [tally_append,tally_append,tally_issue,lowCheck_eq]⟩

theorem Trial.erase (h : Trial E z P x y d i) : E.Trial z P x y d (tally i) := by
  cases h with
  | unit x top =>
    rw [tally_append,initialCheck_eq,tally_operations,number_dispatch_eq,
      (number_dispatch (Prog.unitStep m) P).1]
    exact .unit x top
  | small low c s =>
    rw [tally_append,lowCheck_eq]
    exact .small low c s.erase
  | medium low c p s =>
    rw [tally_append,tally_append,tally_issue,lowCheck_eq]
    exact .medium low c p s.erase

theorem Trial.unique (det : Deterministic E.op) (h : Trial E z P x y d i)
    (g : Trial E z P x v e j) : y = v ∧ d = e ∧ i = j := by
  cases h with
  | unit x high =>
    cases g with
    | unit => exact ⟨rfl,rfl,rfl⟩
    | small low | medium low => simp [high] at low
  | small low c a =>
    cases g with
    | unit _ high => simp [high] at low
    | small _ _ b =>
      obtain ⟨rfl,rfl,rfl⟩ := a.unique det b
      exact ⟨rfl,rfl,rfl⟩
    | medium _ e => simp [c] at e
  | medium low c p a =>
    cases g with
    | unit _ high => simp [high] at low
    | small _ e => simp [c] at e
    | medium _ e q b =>
      obtain rfl := Option.some.inj (c.symm.trans e)
      obtain ⟨rfl,rfl⟩ := det p q
      obtain ⟨rfl,rfl,rfl⟩ := a.unique det b
      exact ⟨rfl,rfl,rfl⟩

end FastLDMI.CallTree
