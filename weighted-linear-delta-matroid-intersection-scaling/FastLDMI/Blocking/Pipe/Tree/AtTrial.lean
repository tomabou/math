import FastLDMI.Blocking.Pipe.Tree.WindowTime

/-! Tickets see the rows of the surviving path, with no stale or future entries. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

def leftLabel (u : Fin N) (b : ℕ) := stampAt u b
def rightLabel (v : Fin N) (b : ℕ) := stampAt v (b+1)

structure Visit (s : Sheet N) (S : Finset (Fin N)) (ll : List (Group N K))
    (b n : ℕ) (items : List (Record N K)) (p : ℕ) (u v : Fin N) : Prop where
  now : Scene s S ll b n (.ask ⟨ll,u,v,b⟩ :: items) p
  later : Scene s S ll (b+2) n items p

namespace Visit
variable (cert : Visit s S ll b n items p u v)
include cert

theorem left : (s (leftLabel u b)).col = ⟨u,b+1⟩ := by
  have r := cert.later.le
  have e : (leftLabel u b).val = b := by simp [leftLabel,stampAt,show b < N by omega]
  rw [cert.now.active.filled _ (.head _) _ (by
    change b ≤ (leftLabel u b).val ∧ (leftLabel u b).val < b+2
    omega),Record.slot]
  simp [e]

theorem right : (s (rightLabel v b)).col = ⟨v,b+1⟩ := by
  have r := cert.later.le
  have e : (rightLabel v b).val = b+1 := by simp [rightLabel,stampAt,show b+1 < N by omega]
  rw [cert.now.active.filled _ (.head _) _ (by
    change b ≤ (rightLabel v b).val ∧ (rightLabel v b).val < b+2
    omega),Record.slot]
  simp [e]

theorem visible (u : Fin N) (w : u ∈ domain S ll) :
    (s u).row.start < b+1 ∧ b+1 ≤ (s u).row.stop :=
  ⟨(cert.now.timeAt u w).1,(Nat.le_succ _).trans (cert.later.timeAt u w).2⟩

theorem active (z : Physical N K) :
    Active.At (sheetRaw s z) (available s) S (domain S ll)
      (sheetRaw s z (leftLabel u b)) (sheetRaw s z (rightLabel v b)) :=
  ⟨cert.now.restricted z,cert.now.stamped (by rw [cert.left]) z,
    cert.now.stamped (by rw [cert.right]) z⟩

end Visit

end
end FastLDMI.Blocking.Tree
