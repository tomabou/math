import FastLDMI.Blocking.Pipe.Scalar.Meter

/-! Translate a contiguous slab into the global column coordinates by one addition. The reverse translation and bit mask are materialized at scalar cost. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

open Pointer
variable {N : ℕ}

structure Inquiry (n N : ℕ) (V W K : Type) where
  table : Survey N V W K
  offset : ℕ
  steps : ℕ
  fits : offset+n ≤ N

namespace Inquiry

variable (y : Inquiry n N V W K)

def slot (j : Fin n) : Fin N := ⟨y.offset+j.val,lt_of_lt_of_le
  (Nat.add_lt_add_left j.isLt _) y.fits⟩

theorem injective : Function.Injective y.slot := by
  intro i j t
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val t))

def jobs (F : Finset (Fin n)) :=
  bits (.window (n := N) y.offset F)

theorem jobs_eq (F : Finset (Fin n)) :
    y.jobs F = ⟨F.image y.slot,3+N*9⟩ := by
  unfold jobs
  rw [bits_sweep]
  refine congrArg (fun s => Result.mk s (3+N*9)) ?_
  ext i
  simp only [mem_filter,mem_univ,true_and,BitScript.run,BitScript.getWindow,mem_image]
  split
  next d =>
    rw [decide_eq_true_eq]
    refine ⟨fun t => ⟨_,t,?_⟩,?_⟩
    · exact Fin.ext (Nat.add_sub_of_le d.1)
    rintro ⟨j,m,e⟩
    have g := congrArg Fin.val e
    simp only [slot] at g
    have z : (⟨i.val-y.offset,d.2⟩ : Fin n) = j := Fin.ext (by simp only;omega)
    rw [z];exact m
  next d =>
    refine iff_of_false (by decide) ?_
    rintro ⟨j,m,rfl⟩
    exact d (by simp [slot])

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
