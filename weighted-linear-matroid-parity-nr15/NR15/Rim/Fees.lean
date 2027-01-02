import NR15.Rim.Blocks

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}
variable {r₀ : Bool}


def small (p : Scale) (a : Deck F n) (g : Fin n → ℕ) (i : Fin n) :=
  g i - cut p a g i

def loose (u b t v : ℕ) := 1+t*(1+u)+v*b

theorem down_fee (q : Reads a g s.1) (e : u ≤ n) (m : ∀ i, g i ≤ t) (b : ℕ) :
    allot false s u b t = loose u b t (amount u g) := by
  rw [paid_steps,front_sum e,show (fun i : Fin n => count false s t i.val) = g from
    funext fun i => count_down q (m _)]
  rfl

theorem up_fee (q : Sight p a χ g t h s) (e : u ≤ n) (b : ℕ) :
    allot true s u b t = loose u b t (amount u (small p a g)) := by
  rw [paid_steps,front_sum e,show (fun i : Fin n => count true s t i.val) = small p a g from
    funext fun i => count_up q i]
  rfl

def dropped (v : Args F) := down v.2.1 v.2.2 v.1.1.1 v.1.1.2 v.1.2
def lifted (v : Args F) := up v.2.1 v.2.2 v.1.1.1 v.1.1.2 v.1.2 v.1.2

theorem pay_down (v : ι → Args F) :
    Paid F v (fun i => dropped (v i))
      (fun i => (allot false (v i).2.1 (v i).1.1.1 (v i).1.1.2 (v i).1.2:ℝ)) :=
  pay_walk false _

theorem pay_up (v : ι → Args F) :
    Paid F v (fun i => lifted (v i))
      (fun i => (allot true (v i).2.1 (v i).1.1.1 (v i).1.1.2 (v i).1.2:ℝ)) :=
  pay_walk true _


end NR15.Rim
