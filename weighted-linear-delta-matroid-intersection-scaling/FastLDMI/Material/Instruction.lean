import FastLDMI.Material.Emit

/-!
# Sparse physical instructions

Rows of each update block are supplied together with their source
indices. The specification uses simultaneous matrix action. The
algorithm uses the two-group serialization.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {b : Layout m n} {f : Fin k → Fin n} {g : Fin k → Fin m}
  {R : Rect K k m} {L : Sq K m}

def insertions (K : Type) [Field K] (g : Fin k → Fin m) : Rect K m k :=
  of fun i j => if g j = i then 1 else 0

def liftMap (g : Fin k → Fin m) (R : Rect K k m) : Sq K m :=
  1 + insertions K g * R

theorem effect_lift (g : Fin k → Fin m) (R : Rect K k m) :
    Effect g R (liftMap g R) := by
  intro x j
  have h : x ᵥ* insertions K g = x ∘ g := by
    ext t; simp [insertions,vecMul,dotProduct]
  rw [liftMap,vecMul_add,vecMul_one,← vecMul_vecMul,h]
  rfl

theorem Effect.eq (h : Effect g R L) : liftMap g R = L := by
  ext i j
  have y := (effect_lift g R (Star.unitVec K i) j).trans (h (Star.unitVec K i) j).symm
  simpa [Star.unitVec] using y

inductive Instruction (K : Type) (m : ℕ)
  | add (w : Ink K m)
  | ordinary (i : Fin m) (row : Fin m → K) (zone : Flags m)
  | many (k : ℕ) (indices : Fin k → Fin m) (rows : Rect K k m)

namespace Instruction

def apply (A : Sq K m) : Instruction K m → Sq K m
  | .add w => paint A w
  | .ordinary i r _ => (fork i r)ᵀ * A * fork i r
  | .many _ g R => (liftMap g R)ᵀ * A * liftMap g R

def width : Instruction K m → ℕ
  | .add _ => 0
  | .ordinary .. => 1
  | .many k .. => k

def broad : Instruction K m → ℕ
  | .many k .. => k
  | _ => 0

def range : Instruction K m → Flags m
  | .ordinary _ _ z => z
  | _ => fun _ => false

def Regular : Instruction K m → Prop
  | .ordinary i r z => (Gate.mk i r z false).Valid
  | .many k .. => k ≤ m
  | _ => True

omit [Field K] in
theorem broad_le (v : Instruction K m) : v.broad ≤ v.width := by
  cases v <;> simp [broad,width]

theorem width_le (v : Instruction K m) (a : v.Regular) : v.width ≤ m := by
  cases v with
  | add _ => exact Nat.zero_le _
  | ordinary i => exact Nat.zero_lt_of_lt i.isLt
  | many => exact a

theorem many_sparse {s : Flags m} (a : Sparse (mask s) L) (t : Chosen s g) (A : Sq K m) :
    apply A (.many k g (selectedRows g L)) = Lᵀ * A * L := by
  rw [apply,(sparse_effect a t).eq]

end Instruction

abbrev Program (K : Type) (m : ℕ) := List (Instruction K m)
def applyList (A : Sq K m) (xs : Program K m) := xs.foldl Instruction.apply A
def width (xs : Program K m) := (xs.map Instruction.width).sum
def breadth (xs : Program K m) := (xs.map Instruction.broad).sum
def frequency (xs : Program K m) (i : Fin m) := (xs.map (fun x => flagged (x.range i))).sum
def Legal (xs : Program K m) (H : ℕ) := (∀ v ∈ xs, v.Regular) ∧ ∀ i, frequency xs i ≤ H

end
end FastLDMI.Material
