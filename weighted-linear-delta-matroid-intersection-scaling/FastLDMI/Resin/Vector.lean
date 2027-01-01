import FastLDMI.Resin.Charge

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Resin
open Global.Finder Jet
noncomputable section

variable {V K : Type} [Field K] {i j h k : V} {x : V → K}
    {s : Slots V} {q : V → ℤ} {J : List V} {u : Record V K}
    {l m n a b : ℕ} {z y : Rod V K} {D E : List (Rod V K)}

variable {O : Layout V K} {e : Note V K} {W T : List (Note V K)}
    {R S : (V → K) → Prop}

variable {r t : Tip K} {ξ : ℕ → K}

variable {v : Link O R S e a b} {g : Trail O S b W}
    {w : Ready O W D} {y₀ : Holds O R a r}
    {before : ∀ i, e.arm = some i → ∀ j, Has W j → O.slots.height j < O.slots.height i}

variable [DecidableEq V] [DecidableEq K]
    {p : e.arm = some i} {l₀ : r.factor ≠ 0}
    {c : tint O} {j₀ : e.coeff ≠ 0}

variable {d : Axis V}


open Star
variable [Fintype V] {v₀ : ℕ → V → K}

def effects (D : List (Rod V K)) (v : ℕ → V → K) (i : V) :=
  (D.map fun z => z.coeff i • v z.key).sum

def column (D : List (Rod V K)) (v : ℕ → V → K) (i : V) :=
  unitVec K i + effects D v i

theorem eval_effects : x ⬝ᵥ effects D v₀ i = value D (fun j => x ⬝ᵥ v₀ j) i := by
  induction D with
  | nil => simp [effects,value]
  | cons z D ih =>
    unfold effects value at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,dotProduct_add,ih,
      dotProduct_smul,smul_eq_mul]

theorem eval_column (v : ∀ x j, O.src x j = x ⬝ᵥ v₀ j) :
    x ⬝ᵥ column D v₀ i = x i + value D (O.src x) i := by
  rw [column,dotProduct_add,dot_unit,eval_effects]
  exact congrArg (fun u => x i + value D u i) (funext fun j => (v x j).symm)

theorem hue_column (w : Ready O W D) (v : ∀ j y, v₀ j y ≠ 0 → O.q y = O.price j) :
    ∀ i j, column D v₀ i j ≠ 0 → O.q j = O.q i := by
  intro i j z
  by_contra t
  have n : i ≠ j := fun y => t (by rw [y])
  suffices effects D v₀ i j = 0 by simp [column,n,this] at z
  have : ∀ z ∈ D, (z.coeff i • v₀ z.key) j = 0 := by
    intro z g
    by_cases h : z.coeff i = 0
    · simp [h]
    have p := ((w.good _ g).scope _ h).2.2.2
    have d : v₀ z.key j = 0 := by_contra fun h => t ((v _ _ h).trans p.symm)
    simp [d]
  clear z w
  induction D with
  | nil => simp [effects]
  | cons z D ih =>
    simp only [effects,List.map_cons,List.sum_cons,Pi.add_apply,this _ (.head _),
      zero_add]
    exact ih (fun _ b => this _ (.tail _ b))


end
end FastLDMI.Resin
