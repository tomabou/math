import FastLDMI.Execution.Steps.Events
import FastLDMI.DTree.Meter
import FastLDMI.Tier.Maximum.Picker

/-! The small selection circuit compares two endpoint registers even when the presence bit is false. Missing endpoints use the valid candidate register. No default element of the terminal type is needed. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq V]

def counted {A : Type} (p : Evaluation A) : MM.Result A := ⟨p.value,p.events.length⟩

def endpoints (x : Root.Ends V) (i : V) : Evaluation (Bool × V × V) :=
  let s := match x with
    | none => (false,i,i)
    | some (j,k) => (true,j,k)
  ⟨s,[.load,.tag,.branch,.literal,.load,.load]⟩

def select (x : Root.Ends V) (i : V) : Evaluation Bool :=
  let s := endpoints x i
  let l := decide (i = s.value.2.1)
  let r := decide (i = s.value.2.2)
  let y := if l then l else r
  let z := if s.value.1 then y else s.value.1
  ⟨z,s.events ++ [.load,.compare,.compare,.branch,.branch,.store]⟩

theorem select_val (x : Root.Ends V) (i : V) :
    (select x i).value = Root.selected x i := by
  rcases x with _|⟨j,k⟩
  · rfl
  by_cases e : i = j <;> simp [select,endpoints,Root.selected,e]

theorem select_exact (x : Root.Ends V) (i : V) :
    counted (select x i) = ⟨Root.selected x i,Root.selectionSteps⟩ := by
  unfold counted
  rw [select_val]
  rfl

/-- Two argument slots carry the mask and its address. The subroutine reads
one bit and returns it through a result slot. -/
def terminalBit (s : Finset V) (i : V) : Evaluation Bool :=
  let a := s
  let j := i
  let u := decide (j ∈ a)
  ⟨u,[.load,.store,.load,.store,.jump,.load,.load,.index,.fetch,.store,.jump,.load]⟩

theorem bit_exact (s : Finset V) (i : V) :
    counted (terminalBit s i) = ⟨decide (i ∈ s),Root.selectionSteps⟩ := rfl

end
end FastLDMI.Emission

/-! One inverse-column read and one mask read precede the tag branch. A right-hand index has no terminal endpoints. The final branch combines the two bits. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq T] [DecidableEq I]

abbrev Column (T I : Type) (m : ℕ) := Fin m → Axes T I

def lookup (c : Column T I m) (D : Finset (Axes T I)) (i : Fin m) :
    Evaluation (Axes T I × Bool) :=
  let j := c i
  let b := decide (j ∈ D)
  ⟨(j,b),[.load,.load,.index,.fetch,.load,.load,.index,.fetch]⟩

def finish (b : Bool) (y : Evaluation Bool) : Evaluation Bool :=
  let z : Evaluation Bool := if b then ⟨true,[.literal]⟩ else ⟨y.value,[.load]⟩
  ⟨z.value,y.events ++ [.branch] ++ z.events ++ [.store,.jump]⟩

theorem finish_exact (b : Bool) (y : Evaluation Bool) :
    counted (finish b y) = ⟨if b then true else y.value,y.events.length + 4⟩ := by
  cases b <;> simp [counted,finish]

def rootBit (c : Column T I m) (x : Root.Ends T) (D : Finset (Axes T I))
    (i : Fin m) : Evaluation Bool :=
  let r := lookup c D i
  let z := Evaluation.either ⟨r.value.1,r.events⟩ (select x) (select none)
  finish r.value.2 z

def maxBit (c : Column T I m) (t : Finset T) (D : Finset (Axes T I))
    (i : Fin m) : Evaluation Bool :=
  let r := lookup c D i
  let z := Evaluation.either ⟨r.value.1,r.events⟩ (terminalBit t) (select none)
  finish r.value.2 z

theorem rootBit_exact (σ : Axes T I ≃ Fin m) (x : Root.Ends T)
    (D : Finset (Axes T I)) (i : Fin m) :
    counted (rootBit σ.symm x D i) = ⟨Root.inSet σ x D i,Root.inSetSteps⟩ := by
  simp only [rootBit,finish_exact,lookup,Evaluation.either,Root.inSet,decide_eq_true_eq]
  cases σ.symm i <;> simp only [Sum.elim_inl,Sum.elim_inr,select_val] <;> rfl

theorem maxBit_exact (σ : Axes T I ≃ Fin m) (t : Finset T)
    (D : Finset (Axes T I)) (i : Fin m) :
    counted (maxBit σ.symm t D i) =
      ⟨Maximum.inside σ t D i,Root.inSetSteps⟩ := by
  simp only [maxBit,finish_exact,lookup,Evaluation.either,Maximum.inside,decide_eq_true_eq]
  cases σ.symm i <;> simp only [Sum.elim_inl,Sum.elim_inr,select_val] <;> rfl

end
end FastLDMI.Emission
