import FastLDMI.Execution.Console.Width

/-! # Choosing advance, high or low and retaining the returned payload -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Console
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000
set_option linter.unusedSectionVars false

variable {Γ Δ Θ A B C K : Type} {m i n x y : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}
local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "R" => Request T W

def move (r : Arg m i K Γ Pg) (δ : Arg m i K Γ (T → ℤ)) (k : Arg m i K Γ Bool) :
    Routine m i K (Γ × Moved T I K W) Pg :=
  .compute ⟨Pg × (T → ℤ) × Bool × Moved T I K W,
    .pair (.old r) (.pair (.old δ) (.pair (.old k) .last)),
    Locals.move (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))⟩

def high (r : Arg m i K Γ Pg) (t : Arg m i K Γ H) (s : Arg m i K Γ (Finset W))
    (e : Arg m i K Γ (Extra T I K)) (f : Arg m i K Γ (W → ℕ)) (δ : Arg m i K Γ (T → ℤ)) :
    Routine m i K Γ Pg :=
  .bind (.service .high ⟨Pg × H × Finset W × Extra T I K × (W → ℕ),
    .pair r (.pair t (.pair s (.pair e f))),
    Locals.high (.fst (.snd .arg)) (.fst .arg) (.fst (.snd (.snd .arg)))
      (.fst (.snd (.snd (.snd .arg)))) (.snd (.snd (.snd (.snd .arg))))⟩)
    (.compute ⟨Pg × (T → ℤ) × Extra T I K × Moved T I K W × Square T I K,
      .pair (.old r) (.pair (.old δ) (.pair (.old e) .last)),
      Locals.lift (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))⟩)

def raise (r : Arg m i K Γ Pg) (t : Arg m i K Γ H) (s : Arg m i K Γ (Finset W))
    (ind : Arg m i K Γ Bool) (f : Arg m i K Γ (W → ℕ)) (δ : Arg m i K Γ (T → ℤ)) :
    Routine m i K Γ Pg :=
  .choose ind
    (.bind (.service .advance (ask r t s f)) (move r δ .off))
    (.decode (.field .phase r)
      (.choose (.high .last)
        (.decode (.field .extra (.old r))
          (high (.old (.old r)) (.old (.old t)) (.old (.old s)) .last
            (.old (.old f)) (.old (.old δ))))
        (.bind (.service (.low .last) (ask (.old r) (.old t) (.old s) (.old f)))
          (move (.old r) (.old δ) (.marked .last)))))

theorem raise_ok (b : Book p) (r : Arg m i K Γ Pg) (t : Arg m i K Γ H) (x : Γ)
    (s : Arg m i K Γ (Finset W)) (ind : Arg m i K Γ Bool)
    (f : Arg m i K Γ (W → ℕ)) (δ : Arg m i K Γ (T → ℤ)) :
    Represents b (commandPlan p (t.val x) (r.val x)
      (.raise (s.val x) (ind.val x) (f.val x) (δ.val x))) (raise r t s ind f δ) x := by
  apply select (v:=ind)
  · apply thenRun
    · apply service (b:=b) (g:=.advance) (x:=x)
      exact .move _ _ _ _
    · intro j
      apply compute
      exact .writeMove _ _ _ j
  · apply openSome (v:=.field .phase r)
    intro z
    apply select (b:=b) (x:=(x,z)) (v:=.high .last)
    · apply openSome (b:=b) (x:=(x,z)) (v:=.field .extra (.old r))
      intro e
      apply thenRun
      · apply service (b:=b) (g:=.high) (x:=((x,z),e))
        exact .high _ _ _ e _
      · intro j
        apply compute
        exact .writeLift _ _ e j
    · apply thenRun
      · apply service (b:=b) (g:=.low .last) (x:=(x,z))
        exact .move _ _ _ _
      · intro j
        apply compute
        exact .writeMove _ _ _ j

end
end FastLDMI.Console
