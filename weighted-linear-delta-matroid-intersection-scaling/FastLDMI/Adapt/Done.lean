import FastLDMI.Adapt.Pick
import FastLDMI.Adapt.Travel

/-!
# A serial specification common to both adaptive implementations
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

structure Done (cutoff : Bool) (X : Rect K k n) (Z : Zones k n) (ℓ : Fin k → ℤ)
    (q : Fin n → ℤ) (o : Output K k n) (t : ℕ) : Prop where
  row : ∀ i : Fin k, i.val < t →
    AtRow cutoff (travel o.step (X i) i.val) (prices o.step q i.val) (Z i) (ℓ i) (o.step i)
  last : o.final = prices o.step q t

abbrev GoodAt (cutoff : Bool) (X : Rect K k n) (Z : Zones k n) (ℓ : Fin k → ℤ)
    (q : Fin n → ℤ) (o : Output K k n) := Done cutoff X Z ℓ q o k

abbrev Good (X : Rect K k n) (Z : Zones k n) (ℓ : Fin k → ℤ)
    (q : Fin n → ℤ) (o : Output K k n) := GoodAt false X Z ℓ q o

def Nonzero (X : Rect K k n) : Prop := ∀ i, X i ≠ 0

def Within (z : Flags n) (x : Fin n → K) := ∀ j, x j ≠ 0 → z j

def Ordered (Z : Zones k n) : Prop :=
  ∀ i j, i < j → ∀ b, Z i b → Z j b → ∀ d, Z i d → Z j d

def Scoped (a : Stage K n) := a.scope a.hub ∧ Within a.scope a.rho

theorem AtRow.scoped {z : Flags n} {l : ℤ}
    (e : AtRow cutoff x q z l a) (t : Within z x) : Scoped a := by
  rw [← e.zone] at t
  refine ⟨t _ e.pivot.1,?_⟩
  intro j nz
  by_cases u : j = a.hub
  · subst j; exact t _ e.pivot.1
  apply t
  intro r
  apply nz
  simp [e.valid.2.2.1,e.valid.2.1,e.extract,divided,Ne.symm u,selected_zero _ _ _ _ r]

theorem Scoped.act (v : Scoped a) (e : a.scope = Z s) (z : Ordered Z)
    (w : s < t) (u : Within (Z t) x) : Within (Z t) (a.act x) := by
  intro j nz
  by_cases h : x j = 0
  · by_cases d : x a.hub = 0
    · exact (nz (by simp [Stage.act,h,d])).elim
    apply z _ _ w a.hub (by rw [← e]; exact v.1) (u _ d)
    rw [← e]
    exact v.2 _ (fun y => nz (by simp [Stage.act,h,y]))
  · exact u _ h

theorem Done.active (e : Done cutoff X Z ℓ q o m) (r : Ordered Z) (h : Z.Support X)
    {p : ℕ} (y : p ≤ m) (u : p ≤ t.val) : Within (Z t) (travel o.step (X t) p) := by
  induction p generalizing t with
  | zero => exact h t
  | succ p ih =>
    let s : Fin k := ⟨p,by omega⟩
    have b := e.row s y
    have c := b.scoped (ih (t:=s) (by omega) le_rfl)
    change Within (Z t) (trace Stage.act o.step (X t) (s.val+1))
    rw [trace_step]
    exact c.act b.zone r u (ih (by omega) (by omega))

theorem Done.scoped (e : Done cutoff X Z ℓ q o m) (r : Ordered Z) (h : Z.Support X)
    (u : t.val < m) : Scoped (o.step t) :=
  (e.row t u).scoped (e.active r h u.le le_rfl)

theorem Done.valid (e : Done cutoff X Z ℓ q o m) :
    ∀ i, i.val < m → (o.step i).Valid :=
  fun i h => (e.row i h).valid

theorem Done.input_ne (e : Done cutoff X Z ℓ q o m) (u : Nonzero X) (i : Fin k) :
    travel o.step (X i) m ≠ 0 :=
  travel_ne e.valid (u i)

theorem Done.pivots (e : GoodAt cutoff X Z ℓ q o) (i : Fin k) :
    Pivots (prices o.step q i.val) (travel o.step (X i) i.val) (o.step i).hub := by
  have h := e.row i i.isLt
  exact h.pivot

theorem Done.prices (e : GoodAt cutoff X Z ℓ q o) (u : p ≤ k) (j : Fin n) :
    prices o.step q p j = q j + ∑ i : Fin k,
      if i.val < p then
        if Z i j then if j = (o.step i).hub then ℓ i else -ℓ i else 0
      else 0 := by
  rw [prices_eq _ _ u]
  simp only [Stage.shift, fun i => (e.row i i.isLt).zone,fun i => (e.row i i.isLt).length]

end
end FastLDMI.Adapt
