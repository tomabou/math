import FastLDMI.Global.Cache.Start

/-! # Contacts during an empty displacement or a simultaneous marked pivot -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage Lineup
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}
variable {x₀ x₁ : Memory V W K}
    {q₁ : Device V W}

abbrev Shift (V W K : Type) := Cot.Physical V W K → Pulse (Cot.Physical V W K)

def CorrectShift (q : Device V W) (P Q : Input V K) (D : Finset V) (f : Shift V W K)
    (u : ℕ) :=
  ∀ R F, Tape.Bare D q.c.d.real F →
    (f (Cot.display P R F)).Ensures (· = Cot.display Q R F) u

theorem shift_none (q : Device V W) (k : P.mat = Q.mat) :
    CorrectShift q P Q ∅ Pulse.ref 1 := by
  intro R F b
  exact ⟨by simp [Cot.display,k],le_rfl⟩

def replace (q : Device V W) (mm : MM.Kernels) (D : Finset V) : Shift V W K :=
  fun y => do
    let R ← Pulse.fst y
    let z ← Pulse.snd y
    let A ← Pulse.fst z
    let S ← Passage.marks q.ω q.c.d D
    let G ← Forward.pivot q.ω mm A S
    let B ← Pulse.flip q.ω q.ω G
    let t ← Pulse.join G B
    Pulse.join R t

variable {U₁ n₁ : ℕ} {B₀ ε S₀ R' C₀ : ℝ} {mm : MM.Kernels}
    {q₀ : Device V W}

theorem shift_pivot (g : Stock q₀.c.γ q₀.c.d)
    (rt : Redo.Scale mm ε S₀ R' B₀ C₀ q₀.ω.len q₀.ω.len N U₁ H u n₁)
    (p : Pivot P.mat D Q.mat) (t : Alt P.mat) (w : Alt Q.mat) :
    CorrectShift q₀ P Q D (replace q₀ mm D)
      (200*(q₀.ω.len+1)^2+Forward.pivotCost B₀ C₀ ε N q₀.ω.len D.card H u .short) := by
  intro R F h
  have a := Tape.real_pivot rt h p t w
  unfold replace
  apply Ensures.mono
  · iterate 3 apply after_time (n:=2) le_rfl
    apply Pulse.fixed (Passage.marks_val g _ _) (Passage.marks_time ..)
    apply Pulse.fixed a.1 a.2
    apply Pulse.fixed (Pulse.flip_val ..) (Pulse.flip_time ..)
    exact ⟨rfl,le_refl 9⟩
  nlinarith only [Nat.zero_le q₀.ω.len,Nat.zero_le (q₀.ω.len^2)]

end
end FastLDMI.Global.Cache
