import Rank2.Forest.Duo

/-! A scalar coefficient of a one- or two-site condition is a sum
of just two row evaluations. The two lists of paths are fixed and have
length at most three. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal

inductive Tag
  | direct
  | diagonal
  | mixed
  | cubic
  | quartic
  deriving DecidableEq

instance : Fintype Tag :=
  ⟨{.direct,.diagonal,.mixed,.cubic,.quartic},fun x => by cases x <;> simp⟩

@[simp] theorem card_tag : Fintype.card Tag = 5 := by decide

namespace Tag
open Duo

variable {m : ℕ} {J T K : Type} [Field K] {i j : Fin m} {s : Support m}
    {a : Left m K} {C : Mid m K} {b : Right m K}

def coeff (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m) : Tag → K
  | .direct => Internal.direct a b i
  | .diagonal => Internal.hit a C b i i
  | .mixed => Internal.mixed a C b i j
  | .cubic => Internal.cubic a C b i j
  | .quartic => Internal.quartic a C b i j

theorem local_iff : Local a C b s ↔ ∀ i j, s i = true → s j = true →
    ∀ u, coeff a C b i j u = 0 := by
  constructor
  · intro h i j hi hj t
    cases t with
    | direct => exact (h.single i hi).first
    | diagonal => exact (h.single i hi).second
    | mixed => exact (h.two hi hj).ij
    | cubic => exact (h.two hi hj).iij
    | quartic => exact (h.two hi hj).iijj
  · intro h
    constructor
    · intro i hi
      exact ⟨h i i hi hi .direct,h i i hi hi .diagonal⟩
    · intro i j _ hi hj
      exact ⟨h i j hi hj .mixed,h i j hi hj .cubic,h j i hj hi .cubic,h i j hi hj .quartic⟩

theorem fail (h : ¬Local a C b s) :
    ∃ i j, s i = true ∧ s j = true ∧ ∃ u, coeff a C b i j u ≠ 0 := by
  simpa [local_iff] using h

def path₁ (c : J) (i j : Fin m) : KeyVec m J T := Duo.apply i j (terminal j c)

def path₂ (c : J) (i j k : Fin m) : KeyVec m J T := Duo.apply i j (path₁ c j k)

def path₃ (c : J) (i j k l : Fin m) : KeyVec m J T := Duo.apply i j (path₂ c j k l)

def west (c : J) (i j : Fin m) : Tag → KeyVec m J T
  | .direct => terminal i c
  | .diagonal => path₁ c i i
  | .mixed => path₁ c i j
  | .cubic => path₂ c i i j + path₂ c i j i
  | .quartic => path₃ c i i j j + path₃ c i j i j + path₃ c i j j i

def east (c : J) (i j : Fin m) : Tag → KeyVec m J T
  | .direct | .diagonal => 0
  | .mixed => path₁ c j i
  | .cubic => path₂ c j i i
  | .quartic => path₃ c j i i j + path₃ c j i j i + path₃ c j j i i

theorem path₁_budget (c : J) (i j : Fin m) :
    Budget (path₁ (T := T) c i j) 18 := (terminal_budget j c).act i j

theorem path₂_budget (c : J) (i j k : Fin m) :
    Budget (path₂ (T := T) c i j k) 108 := (path₁_budget c j k).act i j

theorem path₃_budget (c : J) (i j k l : Fin m) :
    Budget (path₃ (T := T) c i j k l) 648 := (path₂_budget c j k l).act i j

theorem west_budget (c : J) (i j : Fin m) (u : Tag) :
    Budget (west (T := T) c i j u) 1944 := by
  cases u with
  | direct => exact (terminal_budget i c).mono (by decide)
  | diagonal => exact (path₁_budget c i i).mono (by decide)
  | mixed => exact (path₁_budget c i j).mono (by decide)
  | cubic => exact ((path₂_budget c i i j).add (path₂_budget c i j i)).mono (by decide)
  | quartic =>
    exact ((path₃_budget c i i j j).add (path₃_budget c i j i j)).add (path₃_budget c i j j i)

theorem east_budget (c : J) (i j : Fin m) (u : Tag) :
    Budget (east (T := T) c i j u) 1944 := by
  cases u with
  | direct | diagonal => exact Budget.zero.mono (by decide)
  | mixed => exact (path₁_budget c j i).mono (by decide)
  | cubic => exact (path₂_budget c j i i).mono (by decide)
  | quartic =>
    exact ((path₃_budget c j i i j).add (path₃_budget c j i j i)).add (path₃_budget c j j i i)

theorem decompose (P : Palette m J T K) (a : Left m K) (c : J) (i j : Fin m) (u : Tag) :
    coeff a P.C (probe P c) i j u =
    (Internal.row a i * Duo.col P.read (west c i j u)) () () +
    (Internal.row a j * Duo.col P.read (east c i j u)) () () := by
  cases u <;>
    simp only [coeff,Internal.direct,Internal.hit,Internal.mixed,Internal.cubic,Internal.quartic,
      triple,quadruple,west,east,path₁,path₂,path₃,col_zero,col_terminal,Duo.col_apply,col_add,
      Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_zero,Matrix.zero_apply,Matrix.add_apply] <;> abel

theorem small (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m) (u : Tag) (s : Support m)
    (hi : s i = true) (hj : s j = true) (h : coeff a C b i j u ≠ 0) :
    ¬Local a C b s := fun hv => h (local_iff.mp hv _ _ hi hj u)

end Tag
end Rank2.Forest.Circuit
