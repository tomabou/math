import FastLDMI.Audit.Matoya.Scalar
import FastLDMI.Audit.Whole.Pass

/-!
# Integer arrays passed by reference

This is the representation at the two boundaries. The entries of both
stored cost arrays are integers. The scaling argument is already a
field matrix, an integer dimension and a vector of signed weights.
The maps ending in `View` give mathematical interpretations of
the same reports. They do not occur in the recorded instructions.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Reduction Reduction.Physical
set_option maxRecDepth 3700
variable {n x y W : ℕ}

abbrev ProblemZ (n x y : ℕ) (K : Type) := Problem (Vtx n x y) K ℤ

abbrev Saved (n x y : ℕ) (K : Type) :=
  IntegerInput n (x+1) (y+1) K × ProblemZ n x y K

abbrev Payload (n x y : ℕ) (K : Type) :=
  Frame (Vtx n x y) × Scaling.Arg (X n x y K) (labels n x y)

def parityView (p : ProblemZ n x y K) : Parity n x y K :=
  ⟨p.f,p.M,fun i => (p.c i : ℚ)⟩

def frontView (r : Report K (Saved n x y K)) :
    Report K (Expanded n x y K × Parity n x y K) :=
  ⟨(asRat r.value.1,parityView r.value.2),r.steps,r.peak⟩

def preparedView (r : Report K (Payload n x y K)) : Report K (Whole.FrontOutput n x y K) :=
  ⟨(r.value.1,Reduction.Signed.rational r.value.2),r.steps,r.peak⟩

theorem costs_injective {c d : I → ℤ}
    (e : (fun i => (c i : ℚ)) = (fun i => (d i : ℚ))) : c = d :=
  funext fun i => Int.cast_injective (congrFun e i)

theorem input_injective : Function.Injective (asRat (K:=K) (n:=n) (x:=x) (y:=y)) := by
  rintro ⟨a,b,c,d,u⟩ ⟨a',b',c',d',v⟩ e
  simp only [asRat,Input.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,g⟩ := e
  rw [costs_injective g]

theorem parity_injective : Function.Injective (parityView (K:=K) (n:=n) (x:=x) (y:=y)) := by
  rintro ⟨a,b,u⟩ ⟨a',b',v⟩ e
  simp only [parityView,Problem.mk.injEq] at e
  obtain ⟨rfl,rfl,g⟩ := e
  rw [costs_injective g]

theorem front_injective : Function.Injective (frontView (K:=K) (n:=n) (x:=x) (y:=y)) := by
  rintro ⟨⟨i,p⟩,s,q⟩ ⟨⟨j,u⟩,s',q'⟩ e
  simp only [frontView,Report.mk.injEq,Prod.mk.injEq] at e
  obtain ⟨⟨a,b⟩,rfl,rfl⟩ := e
  rw [input_injective a,parity_injective b]

theorem prepared_injective :
    Function.Injective (preparedView (K:=K) (n:=n) (x:=x) (y:=y)) := by
  rintro ⟨⟨i,p⟩,s,q⟩ ⟨⟨j,u⟩,s',q'⟩ e
  simp only [preparedView,Report.mk.injEq,Prod.mk.injEq] at e
  obtain ⟨⟨rfl,b⟩,rfl,rfl⟩ := e
  rw [Reduction.Signed.rational_injective b]

end FastLDMI.Audit.Matoya
