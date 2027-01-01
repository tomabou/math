import FastLDMI.Veil.Value

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Veil
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Shade.Stamp V K)} {c : Shade.Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}
open Shade

def act (o : Event V K) := fan o.hub o.row
def choose (φ : Finset V → Bool) (o : Event V K) := if φ o.scope then 1 else act o

def forward (φ : Finset V → Bool) (r : List (Event V K)) : Matrix V V K :=
  (r.reverse.map (choose φ)).prod

@[simp] theorem forward_nil (φ : Finset V → Bool) :
    forward (K:=K) φ [] = 1 := rfl

theorem snoc (φ : Finset V → Bool) (r : List (Event V K)) (o : Event V K) :
    forward φ (r ++ [o]) = choose φ o * forward φ r := by
  simp [forward]

theorem pivot (a : Step P J X L o Y M) : o.row o.hub = 1 := by
  cases a with
  | branch g => simp [emit,g.fixed,g.branch.ready.1]

theorem act_unit (a : Step P J X L o Y M) : IsUnit (act o).det :=
  fan_unit (pivot a)

theorem act_local (a : Step P J X L o Y M) : LocalTo Y.m (act o) := by
  intro i j n
  by_cases e : i = o.hub
  · subst i
    rw [act,fan,updateRow_self] at n
    exact ((a.scope _).mp a.hub).trans ((a.scope _).mp (a.mask n)).symm
  rw [act,fan,updateRow_ne e] at n
  exact LocalTo.one _ n

theorem structure_of (u : Extracted P J X L r Y M) (φ : Finset V → Bool) :
    IsUnit (forward φ r).det ∧ LocalTo Y.m (forward φ r) := by
  induction u with
  | nil => exact ⟨by simp,LocalTo.one _⟩
  | @snoc r W B Y M o w a ih =>
    have k : LocalTo Y.m (forward φ r) := fun _ _ h => a.finer (ih.2 h)
    rw [snoc,choose]
    split
    · rw [one_mul];exact ⟨ih.1,k⟩
    rw [det_mul]
    exact ⟨(act_unit a).mul ih.1,(act_local a).mul k⟩

theorem future (a : Step P J X L o Y M) (i : V) : band X i ⊆ band Y i :=
  fun _ w => in_band.mpr (a.finer (in_band.mp w))

theorem absent (u : Extracted P J X L r Y M) (b : Shade.Closed D φ) (p : φ (band Y i) = true) :
    forward φ r i = (1 : Matrix V V K) i := by
  induction u with
  | nil => rfl
  | @snoc r W B Y M o w g ih =>
    have h := ih (b.reduce (future g i) p)
    rw [snoc,choose]
    split
    · rw [one_mul,h]
    rename_i k
    have n : i ≠ o.hub := by
      rintro rfl
      rw [step_in g g.hub] at p
      contradiction
    rw [act,other_row n,h]


end
end FastLDMI.Veil
