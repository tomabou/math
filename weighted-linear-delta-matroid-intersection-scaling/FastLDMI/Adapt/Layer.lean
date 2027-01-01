import FastLDMI.Adapt.Spread

/-!
# Dividing a schedule around the temporal midpoint

The right half receives both the transformed rows and the final price
of the left half. These are precisely the serial inputs at the split.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {cutoff : Bool}
variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

structure Layer (K : Type) (k n : ℕ) where
  out : Output K k n
  factor : Rect K k n

structure Layer.Valid (cutoff : Bool) (X : Rect K k n) (Z : Zones k n) (ℓ : Fin k → ℤ) (q : Fin n → ℤ)
    (a : Layer K k n) : Prop where
  correct : GoodAt cutoff X Z ℓ q a.out
  action : Boosts a.out.step a.factor

variable {l : Layer K (early k) n} {r₁ : Layer K (late k) n}

def carry (X : Rect K k n) (l : Layer K (early k) n) :=
  spread l.out.step l.factor (draw X (after k))

def combine (l : Layer K (early k) n) (r₁ : Layer K (late k) n) : Layer K k n :=
  ⟨⟨merge l.out.step r₁.out.step,r₁.out.final⟩,
    Sweep.stack (spread r₁.out.step r₁.factor l.factor) r₁.factor⟩

theorem carry_ne (r : Nonzero X)
    (h : Layer.Valid cutoff (draw X (before k)) (Z ∘ before k) (ℓ ∘ before k) q l) :
    Nonzero (carry X l) := by
  intro i
  rw [carry,boosts_row h.action]
  exact travel_ne h.correct.valid (r _)

theorem combine_valid
    (a : Layer.Valid cutoff (draw X (before k)) (Z ∘ before k) (ℓ ∘ before k) q l)
    (b : Layer.Valid cutoff (carry X l) (Z ∘ after k) (ℓ ∘ after k) l.out.final r₁) :
    Layer.Valid cutoff X Z ℓ q (combine (k:=k) l r₁) := by
  refine ⟨⟨?_,?_⟩,a.action.merge b.action⟩
  · intro i _
    rcases halves i with ⟨s,rfl⟩|⟨s,rfl⟩
    · simp only [combine,merge_before,travel,prices,
        show (before k s).val = s.val from rfl,trace_early _ _ _ _ s.isLt.le]
      exact a.correct.row s s.isLt
    · simp only [combine,merge_after,travel,prices,
        show (after k s).val = early k+s.val from rfl,trace_late _ _ _ _ s.isLt.le]
      have y := b.correct.row s s.isLt
      rw [carry,boosts_row a.action,a.correct.last] at y
      exact y
  · simp only [combine,prices,trace_merge]
    rw [b.correct.last,a.correct.last]

def single (a : Stage K n) (q : Fin n → ℤ) : Layer K 1 n :=
  ⟨⟨fun _ => a,q⟩,of fun _ => -a.rho⟩

theorem single_valid {X : Rect K 1 n} {ℓ : Fin 1 → ℤ} {Z : Zones 1 n} {r : Fin n → ℤ}
    (e : AtRow cutoff (X 0) q (Z 0) (ℓ 0) a) (t : r = a.pay q) :
    Layer.Valid cutoff X Z ℓ q (single a r) := by
  refine ⟨⟨?_,?_⟩,Boosts.singleton (fun _ => a)⟩
  · intro i y
    rw [Subsingleton.elim i 0]
    exact e
  · exact t

def emptyLayer (K : Type) (q : Fin n → ℤ) : Layer K 0 n :=
  ⟨⟨Fin.elim0,q⟩,of Fin.elim0⟩

theorem empty_valid (cutoff : Bool) (X : Rect K 0 n) (Z : Zones 0 n) (ℓ : Fin 0 → ℤ) (q : Fin n → ℤ) :
    Layer.Valid cutoff X Z ℓ q (emptyLayer K q) :=
  ⟨⟨fun i => Fin.elim0 i,rfl⟩,Boosts.empty _ _⟩

end
end FastLDMI.Adapt
