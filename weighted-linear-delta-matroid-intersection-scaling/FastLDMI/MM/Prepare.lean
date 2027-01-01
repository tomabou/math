import FastLDMI.MM.Selector

/-! Array expressions gathering the principal block and the two factors.
Each read of a selected coordinate is an indexed access to the compact
array. The selector matrix itself need never be written. -/

namespace FastLDMI.MM.Schur
open Expr Matrix
abbrev Parts (F : Type) (m k : ℕ) := Sq F k × Rect F m k × Rect F k m
abbrev Indexed (F : Type) (m k : ℕ) := Sq F m × (Fin k → Fin m)

variable {F : Type} [Field F] [DecidableEq F] {m k : ℕ}

def extract : Expr F (Indexed F m k) (Sq F k) :=
  matrix (fst.up.up.cell (snd.up.up.read snd.up) (snd.up.up.read snd))

def gatherLeft : Expr F (Indexed F m k) (Rect F m k) :=
  matrix <| (fst.up.up.cell snd.up (snd.up.up.read snd)).add
    ((same snd.up (snd.up.up.read snd)).pick one zero)

def gatherRight : Expr F (Indexed F m k) (Rect F k m) :=
  matrix <| ((same snd (snd.up.up.read snd.up)).pick one zero).sub
    (fst.up.up.cell (snd.up.up.read snd.up) snd)

def prepare : Expr F (Indexed F m k) (Parts F m k) :=
  extract.pair (gatherLeft.pair gatherRight)

theorem gatherLeft_val (A : Sq F m) (f : Fin k → Fin m) :
    gatherLeft.val (A,f) = outerLeft A f := by
  rw [outerLeft,mul_selector]
  ext i j
  change A i (f j) + (if decide (i = f j) then 1 else 0) = _
  simp [selector]

theorem gatherRight_val (A : Sq F m) (f : Fin k → Fin m) :
    gatherRight.val (A,f) = outerRight A f := by
  rw [outerRight,selectorT_mul]
  ext i j
  change (if decide (j = f i) then 1 else 0) - A (f i) j = _
  simp [selector]

theorem prepare_val (A : Sq F m) (f : Fin k → Fin m) :
    prepare.val (A,f) = (core A f,outerLeft A f,outerRight A f) := by
  simp only [prepare,pair,gatherLeft_val,gatherRight_val]
  rfl

theorem prepare_work (s : Seed) :
    (prepare (F := F) (m := m) (k := k)).work s =
      plan k k 35 + (plan m k 56 + plan k m 56 + 2) + 2 := rfl

end FastLDMI.MM.Schur
