import NR15.WP.Award

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}

structure Patron (p : Atlas R V A) (s : ℕ → ℕ) (χ : ℕ → Bool) (T : Caps) : Prop where
  old : Heads V s
  prior : ∀ i ∈ V, p.key (s i) = p.key i
  funds : Funds p s χ T
  unique : ∀ i ∈ leaders V s, χ i = true → i ∉ T true →
    ∀ j ∈ leaders V s, χ j = true → p.key j = p.key i → j = i

def White (p : Atlas R V A) (s : ℕ → ℕ) (χ : ℕ → Bool) (T : Caps) (i : ℕ) :=
  ∀ j ∈ leaders V s, p.key j = p.key i → χ j = false → j ∈ T false

structure Lone (p : Atlas R V A) (s : ℕ → ℕ) (χ : ℕ → Bool) (T : Caps) (i : ℕ) : Prop where
  old : i ∈ leaders V s
  black : χ i = true
  fresh : i ∉ T true

theorem Full.alias (h : Full p s χ T i) (e : p.key i = p.key j) :
    Full p s χ T j := fun _ u v => h _ u (v.trans e.symm)

theorem White.alias (h : White p s χ T i) (e : p.key i = p.key j) :
    White p s χ T j := fun _ u v => h _ u (v.trans e.symm)

theorem Full.white (h : Full p s χ T i) :
    White p s χ T i := fun j u v e => e ▸ h j u v

theorem Lone.not_full (h : Lone p s χ T i) (e : p.key i = p.key j) :
    ¬Full p s χ T j := fun u => h.fresh (h.black ▸ u i h.old e)

theorem Lone.le (h : Lone p s χ T i) (f : Patron p s χ T)
    (v : j ∈ V) (w : p.key i = p.key j) : i ≤ j :=
  le_of_not_gt fun lt => h.fresh (h.black ▸ f.funds _ h.old _ v w lt)

theorem Lone.out (h : Lone p s χ T i) (f : Patron p s χ T)
    (l : j < i) : j ∉ (p.group i).part :=
  fun o => l.not_ge (h.le f (Atlas.mem_iff.mp o).1 (Atlas.mem_iff.mp o).2.symm)

theorem White.split (h : White p s χ T i) :
    Full p s χ T i ∨ ∃ j, Lone p s χ T j ∧ p.key j = p.key i := by
  by_cases v : Full p s χ T i
  · exact .inl v
  unfold Full at v
  push Not at v
  obtain ⟨j,t,w,r⟩ := v
  cases e : χ j
  · exact False.elim (r (e.symm ▸ h j t w e))
  exact .inr ⟨j,⟨t,e,e ▸ r⟩,w⟩

theorem White.early (_h : White p s χ T i) (f : Patron p s χ T)
    (u : i ∈ leaders V s) (w : j ∈ V) (lt : j < i) (e : p.key i = p.key j) :
    i ∈ T (χ i) := f.funds _ u _ w e lt

theorem White.other (h : White p s χ T i) (f : Patron p s χ T)
    (u : i ∈ leaders V s) (v : j ∈ leaders V s)
    (e : p.key j = p.key i) (m : j ≠ i) (z : χ j = true) :
    i ∈ T (χ i) := by
  cases x : χ i
  · exact h _ u rfl x
  exact by_contra fun t => m (f.unique _ u x t _ v z e)

end NR15.WP
