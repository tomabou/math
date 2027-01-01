import FastLDMI.Blocking.AxisPivot

/-! Scalar cells for the fixed-table reduction. Arguments are addresses or
individual values. This small set of scalar combinators has no free map combinator.
Tests of the outer and inner tags of a paired axis are both charged. -/

namespace FastLDMI.Blocking.Cells
open LDMI MM

variable {T I K U : Type} [DecidableEq T] [DecidableEq I] [DecidableEq U]
    [Field K] {A B : Type}

def atMask (s : Finset U) (i : U) : Result Bool := ⟨decide (i ∈ s),1⟩
def atMatrix (M : LDMI.Mat U K) (i j : U) : Result K := ⟨M i j,1⟩
def atMate (m : U → U) (i : U) : Result U := ⟨m i,1⟩
def off : Result Bool := ⟨false,1⟩
def on : Result Bool := ⟨true,1⟩
def zero : Result K := ⟨0,1⟩

def conj (a b : Result Bool) : Result Bool :=
  ⟨a.value && b.value, a.cost + b.cost + 1⟩
def disj (a b : Result Bool) : Result Bool :=
  ⟨a.value || b.value, a.cost + b.cost + 1⟩
def parity (a b : Result Bool) : Result Bool :=
  ⟨xor a.value b.value, a.cost + b.cost + 1⟩
def neg (a : Result Bool) : Result Bool := ⟨!a.value,a.cost+1⟩

/-- Charge for one execution of a conditional. -/
def choose (a : Result Bool) (y n : Unit → Result B) : Result B :=
  let b := if a.value then y () else n ()
  ⟨b.value,a.cost+b.cost+1⟩

def branch (x : A ⊕ B) (y : A → Result U) (n : B → Result U) : Result U :=
  let b := match x with | .inl i => y i | .inr j => n j
  ⟨b.value,b.cost+1⟩

def active (live : Finset T) (x : Axes T I) : Result Bool :=
  branch x (atMask live) (fun _ => on)

def trim (M : LDMI.Mat (Axes T I) K) (live : Finset T) (x y : Axes T I) :
    Result K :=
  choose (conj (active live x) (active live y))
    (fun _ => atMatrix M x y) (fun _ => zero)

def pair (t : Finset T) (s : Finset I) (x : Axes T I) : Result Bool :=
  branch x (atMask t) (fun z => branch z (atMask s) (atMask s))

def project (m : U → U) (x : Axes U U) : Result U :=
  branch x (fun i => ⟨i,1⟩) (fun z => branch z (fun i => ⟨i,1⟩) (atMate m))

def valid (term : Finset U) (x : Axes U U) : Result Bool :=
  branch x (atMask term) (fun z =>
    branch z (fun i => neg (atMask term i)) (fun i => neg (atMask term i)))

def lookup (M : LDMI.Mat U K) (i j : Result U) : Result K :=
  let x := atMatrix M i.value j.value
  ⟨x.value, i.cost+j.cost+x.cost⟩

def expand (M : LDMI.Mat U K) (term : Finset U) (m : U → U)
    (x y : Axes U U) : Result K :=
  choose (conj (valid term x) (valid term y))
    (fun _ => lookup M (project m x) (project m y)) (fun _ => zero)

def gather (t s term : Finset U) (m : U → U) (x : U) : Result Bool :=
  let j := atMate m x
  let y := disj (disj (atMask t x) (atMask s x))
    (conj (neg (atMask term x)) (atMask s j.value))
  ⟨y.value, j.cost + y.cost⟩

omit [DecidableEq I] in
theorem active_cost (live : Finset T) (x : Axes T I) :
    (active live x).cost = 2 := by cases x <;> rfl

omit [DecidableEq I] in
theorem trim_cost (M : LDMI.Mat (Axes T I) K) (live : Finset T) (x y : Axes T I) :
    (trim M live x y).cost = 7 := by
  simp only [trim,choose,conj,active_cost]
  split <;> rfl

theorem pair_cost (t : Finset T) (s : Finset I) (x : Axes T I) :
    (pair t s x).cost ≤ 3 := by
  rcases x with i | (i | i) <;> simp [pair, branch, atMask]

theorem expand_cost (M : LDMI.Mat U K) (term : Finset U) (m : U → U)
    (x y : Axes U U) : (expand M term m x y).cost ≤ 17 := by
  have valid_le (a : Axes U U) : (valid term a).cost ≤ 4 := by
    rcases a with i | (i | i) <;> simp [valid,branch,atMask,neg]
  have project_le (a : Axes U U) : (project m a).cost ≤ 3 := by
    rcases a with i | (i | i) <;> simp [project,branch,atMate]
  have h := valid_le x
  have h' := valid_le y
  have g := project_le x
  have g' := project_le y
  simp only [expand,choose,conj,lookup,atMatrix,zero]
  split <;> dsimp only <;> omega

theorem gather_cost (t s term : Finset U) (m : U → U) (x : U) :
    (gather t s term m x).cost = 9 := rfl

def mask [Fintype U] (axis : Axis U) (f : U → Result Bool) :=
  let y := Emit.fill axis false f
  (⟨Emit.bits y.value, y.cost⟩ : Result (Finset U))

theorem mask_spec [Fintype U] (axis : Axis U) (f : U → Result Bool)
    {k : ℕ} (h : ∀ i, (f i).cost ≤ k) :
    (∀ i, i ∈ (mask axis f).value ↔ (f i).value = true) ∧
    (mask axis f).cost ≤ 8+(7+k)*axis.len := by
  obtain ⟨hv,hc⟩ := Emit.fill_spec axis false f (fun i => (f i).value) (fun _ => rfl) h
  exact ⟨fun i => by simp [mask,hv],hc⟩

end FastLDMI.Blocking.Cells
