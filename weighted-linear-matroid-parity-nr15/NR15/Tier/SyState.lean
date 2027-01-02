import NR15.Tier.SxChoice
/-! The independent process for a white pair. A ray is expressed in
the two coordinates at the beginning of the current sweep. All
incoming rows descend at the same rate, including the source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}

abbrev Ray (F : Type) := F × F

def probe (a v : Ray F) := a.1*v.1 + a.2*v.2
def tweak (u v : Ray F) (b : F) : Ray F := (u.1 - b*v.1,u.2 - b*v.2)

@[simp] theorem probe_tweak (a u v : Ray F) (b : F) :
    probe a (tweak u v b) = probe a u - b*probe a v := by
  unfold probe tweak
  dsimp
  ring
@[simp] theorem tweak_zero (u v : Ray F) : tweak u v 0 = u := by simp [tweak]
@[simp] theorem tweak_back (u v : Ray F) (b : F) :
    tweak (tweak u v b) v (-b) = u := by simp [tweak]

abbrev Arc (F : Type) := ℤ × Ray F
abbrev ArrayIn (F : Type) := ℕ × Mem (Arc F)
abbrev State (F : Type) := ℕ × Arc F × Arc F × ℕ × F
abbrev Mode (F : Type) := ℕ × F
abbrev Coil (F : Type) := ℕ × F

def time (s : State F) := s.1
def left (s : State F) := s.2.1
def right (s : State F) := s.2.2.1
def coil (s : State F) := s.2.2.2

def slack (a r : Arc F) (t : ℕ) := a.1+r.1-t
def value (a r : Arc F) (t : ℕ) :=
  if slack a r t = 0 then probe a.2 r.2 else 0
def Hi (A : ArrayIn F) (t : ℕ) (r : Arc F) :=
  ∀ i < A.1, probe (A.2 i).2 r.2 ≠ 0 → 0 ≤ slack (A.2 i) r t
def Hit (A : ArrayIn F) (t : ℕ) (r : Arc F) :=
  ∃ i < A.1, value (A.2 i) r t ≠ 0
def Weak (A : ArrayIn F) (s : State F) (x y : F) :=
  ∀ i < A.1, x * value (A.2 i) (left s) (time s) +
    y * value (A.2 i) (right s) (time s) = 0
def Room (A : ArrayIn F) (s : State F) :=
  ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ Weak A s x y

structure Solid (A : ArrayIn F) (s : State F) : Prop where
  first : Hi A (time s) (left s)
  last : Hi A (time s) (right s)
  high : 0 < (coil s).1 → (left s).1 - (right s).1 = 2*(coil s).1
  flat : (coil s).1 = 0 → (coil s).2 = 0

inductive Pick (A : ArrayIn F) (s : State F) : Mode F → Prop
  | sleep (w : ¬Hit A (time s) (left s)) (q : ¬Hit A (time s) (right s)) :
      Pick A s (0,0)
  | fall (w : ¬Hit A (time s) (left s)) (q : Hit A (time s) (right s)) :
      Pick A s (1,0)
  | grow (x : F) (w : Hit A (time s) (left s)) (q : Weak A s (-x) 1) :
      Pick A s (2,x)
  | enter (z : ¬ Room A s) : Pick A s (3,0)

end NR15.Solo
