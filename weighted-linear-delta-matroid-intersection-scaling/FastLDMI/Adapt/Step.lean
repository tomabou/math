import FastLDMI.Rebuild.Hub
import FastLDMI.Frontier.Fork
import FastLDMI.Sweep.Walk

/-!
# The one-step data of adaptive fan normalization

Prices are taken immediately before choosing the hub. Both the input
and the normalized row are kept for reconstruction. A linked list of
the local coordinates accelerates short-height calculations.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}

structure Stage (K : Type) (n : ℕ) where
  hub : Fin n
  row : Fin n → K
  norm : Fin n → K
  rho : Fin n → K
  price : Fin n → ℤ
  len : ℤ
  scope : Flags n
  members : List (Fin n)

structure Output (K : Type) (k n : ℕ) where
  step : Fin k → Stage K n
  final : Fin n → ℤ

variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

namespace Stage

def Valid (a : Stage K n) : Prop :=
  Pivots a.price a.row a.hub ∧ a.norm = divided a.hub a.row ∧
  a.rho = a.norm - Star.unitVec K a.hub ∧
  a.members = (List.finRange n).filter a.scope

def act (a : Stage K n) (x : Fin n → K) : Fin n → K := x - x a.hub • a.rho

def shift (a : Stage K n) (i : Fin n) : ℤ :=
  if a.scope i then if i = a.hub then a.len else -a.len else 0

def pay (a : Stage K n) (q : Fin n → ℤ) (i : Fin n) := q i + a.shift i

omit [Field K] in
theorem pay_apply (a : Stage K n) (q : Fin n → ℤ) (i : Fin n) :
    a.pay q i = if a.scope i then grow q a.hub a.len i else q i := by
  cases h : a.scope i <;> simp [pay,shift,grow,h,sub_eq_add_neg]; split <;> rfl

theorem Valid.pivot (v : a.Valid) : Pivots a.price a.row a.hub := v.1

theorem Valid.ready (v : a.Valid) : Ready a.price a.hub a.norm := by
  rw [v.2.1]
  exact v.pivot.ready

theorem Valid.zero (v : a.Valid) : a.rho a.hub = 0 := by
  rw [v.2.2.1,Pi.sub_apply,v.ready.1]
  simp

theorem Valid.act_ne (v : a.Valid) (z : x ≠ 0) : a.act x ≠ 0 := by
  intro e
  have y := congrFun e a.hub
  simp only [act,Pi.sub_apply,Pi.smul_apply,v.zero,smul_zero,sub_zero,Pi.zero_apply] at y
  apply z
  simpa [act,y] using e

theorem Valid.members (v : a.Valid) (j : Fin n) : j ∈ a.members ↔ a.scope j := by
  rw [v.2.2.2]; simp

theorem Valid.nodup (v : a.Valid) : a.members.Nodup := by
  rw [v.2.2.2]
  exact (List.nodup_finRange n).filter _

theorem Valid.size (v : a.Valid) : a.members.length = (mask a.scope).card := by
  rw [← List.toFinset_card_of_nodup v.nodup]
  congr 1
  ext i; simp [mask,v.members]

theorem fan_eq (b : Fin n) (x : Fin n → K) :
    fan b x = fork b (x - Star.unitVec K b) := by
  ext i j
  by_cases e : b = i
  · subst i
    simp [fan,fork_cell,Star.delta]
  · simp [fan,fork_cell,e,Ne.symm e,one_apply]

theorem Valid.move (v : a.Valid) :
    (fan a.hub a.norm)⁻¹ = fork a.hub (-a.rho) := by
  rw [fan_eq,← v.2.2.1,fork_inverse v.zero]

theorem Valid.applies (v : a.Valid) (x : Fin n → K) :
    x ᵥ* (fan a.hub a.norm)⁻¹ = a.act x := by
  rw [v.move,← mulVec_transpose,fork_back,smul_neg,← sub_eq_add_neg]
  rfl

end Stage
end
end FastLDMI.Adapt
