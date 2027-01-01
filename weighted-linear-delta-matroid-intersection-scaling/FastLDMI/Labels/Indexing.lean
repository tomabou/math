import FastLDMI.Integer

/-! Explicit storage coordinates and integer specifications on arbitrary finite labels. -/

namespace FastLDMI.Labels
open LDMI Finset
open scoped symmDiff

variable {K : Type} {V X Y : Type*} {n x y : ℕ}

abbrev IntegerInput (V X Y : Type*) (K : Type) := LDMI.Input V X Y K ℤ

abbrev Result (V X Y : Type*) := Option (Triple V X Y)

/-- The layout of a given input. The sum tags keep public and private
coordinates distinct even if their label types coincide. -/
structure Indexing (n x y : ℕ) (V X Y : Type*) where
  pub : Fin n ≃ V
  fst : Fin x ≃ X
  snd : Fin y ≃ Y

/-- Cardinality and supremum are used only in bounds. The layout
makes the types finite, including when one or more are empty. -/
noncomputable def inputSize (V X Y : Type*) : ℕ :=
  LDMI.inputSize (Nat.card V) (Nat.card X) (Nat.card Y)

noncomputable def maxWeight (J : IntegerInput V X Y K) : ℕ :=
  ⨆ v, (J.w v).natAbs

def reward (J : IntegerInput V X Y K) (u : Triple V X Y) : ℤ :=
  ∑ i ∈ u.1, J.w i

section
variable [Field K]

def Skew {U : Type*} (A : Mat U K) : Prop := ∀ i j, A i j = - A j i

def IsSkew (J : IntegerInput V X Y K) : Prop := Skew J.left ∧ Skew J.right

/-- The two principal determinants in the original LDMI predicate. -/
def Common (J : IntegerInput V X Y K) (u : Triple V X Y) : Prop := by
  classical
  exact J.Feasible u

def IntegerSpec (J : IntegerInput V X Y K) : Result V X Y → Prop
  | some u => Common J u ∧ ∀ v, Common J v → reward J v ≤ reward J u
  | none => ¬ ∃ v, Common J v

end

namespace Indexing

variable (e : Indexing n x y V X Y)

def left := e.pub.sumCongr e.fst

def right := e.pub.sumCongr e.snd

/-- The array contents representing the labeled input in this layout. -/
def encode (J : IntegerInput V X Y K) : FastLDMI.IntegerInput n x y K where
  left i j := J.left (e.left i) (e.left j)
  tl := J.tl.map e.left.symm.toEmbedding
  right i j := J.right (e.right i) (e.right j)
  tr := J.tr.map e.right.symm.toEmbedding
  w i := J.w (e.pub i)

/-- Interpret the bits in each of the three returned masks. -/
def witness : Witness n x y ≃ Triple V X Y :=
  e.pub.finsetCongr.prodCongr (e.fst.finsetCongr.prodCongr e.snd.finsetCongr)

def answer : LDMI.Result n x y ≃ Result V X Y := e.witness.optionCongr

include e in
theorem size_eq : LDMI.inputSize n x y = inputSize V X Y := by
  simp only [inputSize, ← Nat.card_congr e.pub, ← Nat.card_congr e.fst,
    ← Nat.card_congr e.snd, Nat.card_fin]

theorem maxWeight_eq (J : IntegerInput V X Y K) :
    FastLDMI.maxWeight (e.encode J) = maxWeight J := by
  rw [FastLDMI.maxWeight, sup_univ_eq_ciSup]
  exact e.pub.iSup_comp (g := fun i => (J.w i).natAbs)

theorem reward_eq (J : IntegerInput V X Y K) (u : Witness n x y) :
    FastLDMI.reward (e.encode J) u = reward J (e.witness u) :=
  (sum_map u.1 e.pub.toEmbedding J.w).symm

end Indexing

end FastLDMI.Labels
