import FastLDMI.Tier.Target.Requests

/-! # Label and price of each occupied or idle test seat -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}



variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}


def stamp (g : V → V) (u : Slots V) (i : V) :=
  match u i with
  | none => g i
  | some z => z.1

def due (η : Words V) (u : Slots V) (i : V) :=
  match u i with
  | none => 0
  | some z => -η.rate z.1 z.2

def forms (η : Words V) (g : V → V) (u : Slots V) (X : Matrix V V K) :=
  Matrix.of fun i j =>
    match u i with
    | none => 0
    | some z => if z.1 = g j then X (η.row z.1 z.2) j else 0

theorem stamp_yes (a : σ₀ i = some (h,j)) (g : V → V) : stamp g σ₀ i = h := by
  rw [stamp,a]

theorem stamp_no (a : σ₀ i = none) (g : V → V) : stamp g σ₀ i = g i := by
  rw [stamp,a]

theorem due_yes (a : σ₀ i = some (h,j)) (η : Words V) : due η σ₀ i = -η.rate h j := by
  rw [due,a]

theorem forms_yes {u : V} (a : σ₀ i = some (h,u)) (e : h = g j) :
    forms η g σ₀ X i j = X (η.row h u) j := by
  simp only [forms,of_apply,a,if_pos e]

theorem forms_need (a : forms η g σ₀ X i j ≠ 0) :
    ∃ u, σ₀ i = some (g j,u) := by
  cases v : σ₀ i with
  | none => simp [forms,v] at a
  | some z =>
    obtain ⟨h,u⟩ := z
    have e : h = g j := by
      by_contra r
      simp [forms,v,r] at a
    exact ⟨u,by rw [e]⟩

theorem forms_mul (v : Aligned g B) : forms η g σ₀ X * B = forms η g σ₀ (X*B) := by
  ext i j
  cases a : σ₀ i with
  | none => simp [forms,a,Matrix.mul_apply]
  | some z =>
    by_cases d : z.1 = g j
    · simp only [Matrix.mul_apply,forms,a,of_apply,if_pos d]
      refine sum_congr rfl fun u _ => ?_
      by_cases r : B u j = 0
      · simp [r]
      rw [if_pos (d.trans (v r).symm)]
    simp only [Matrix.mul_apply,forms,a,of_apply,if_neg d]
    refine sum_eq_zero fun u _ => ?_
    by_cases r : B u j = 0
    · simp [r]
    rw [if_neg (fun h => d (h.trans (v r))),zero_mul]

theorem Loaded.vacant (z : Loaded σ D₀ σ₀) (a : σ i ≠ i) : σ₀ i = none := by
  cases e : σ₀ i with
  | none => rfl
  | some y => exact (a (z.slots (j:=y.2) (h:=y.1) e).1).elim

theorem Loaded.shared (z : Loaded σ D₀ σ₀) (g : V → V) :
    SameReal σ g (stamp g σ₀) := fun i r => (stamp_no (z.vacant r) g).symm
end
end FastLDMI.Tier.Target
