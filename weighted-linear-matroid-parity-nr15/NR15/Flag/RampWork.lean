import NR15.Flag.RampBridge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

open Ridge
variable {X Y₀ : Debt.Rule} {α β M₀ : ℕ}
    {T T' : Tape F} {T₁ : ℕ → Station.Node F N} {D₁ : ℕ → Stroke F N}
    {δ : ℝ}

variable {a₀ a₁ b₀ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
    {G : Grid F} {B₀ : Mix.Form F N}

variable {D₂ : ℕ → Stroke F N} {T₂ : ℕ → Station.Node F N}
    {T'' : Tape F} {u : ℕ}
    (z : Chamber.Means δ p K R h S L J l)

open Bridge
variable {A₀ : Type} {a₁' : Rack.ListAt} {c : Bool}
    {ι : Type} {w : ι → ℝ} {d : ℝ}

variable {B' : Mem (Mix.Reg F N)} {view : A₀ → Index × Bridge.Book F}
    {run : Cascade.Act F A₀}
    {x₀ x₁ x₂ : A₀}
    {Inv : ℕ → (ℕ → Station.Node F N) → (ℕ → Stroke F N) → A₀ → Prop}

/-- The column registry is fixed before solving this chain. Its immutable
child columns can be consulted without querying future activation choices. -/
structure Directory (p : Level.Sound N x) (q : Fold.Slot x) (K J l : ℕ)
    (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (a₁' : Rack.ListAt) (B' : Mem (Mix.Reg F N)) : Prop where
  external : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q)
  records : ∀ i < Ridge.finish p q, Mix.Records (Rack.atIds a₁' i) (B' i)
  small : ∀ i < Ridge.finish p q, ∀ c,
    (Mix.get (Rack.atIds a₁' i) c).1 + 1 ≤ 6*Ridge.allot p q c i
  consistent : ∀ o t, o+t ≤ Ridge.finish p q → Mix.consistent (Rack.scope B' o t)
  avoids : ∀ i < Ridge.finish p q, ∀ c j v, B' i c j v → j ∉ Zone.arms K (Ridge.rank p q)

structure Entry (p : Level.Sound N x) (q : Fold.Slot x) (K J l h S : ℕ)
    (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (a₁' : Rack.ListAt) (B' : Mem (Mix.Reg F N)) (view : A₀ → Index × Bridge.Book F)
    (n : ℕ) (T₀ : ℕ → Station.Node F N) (D₀ : ℕ → Stroke F N) (x₀ : A₀) : Prop where
  index : (view x₀).1 = (a₁',S*h,l)
  course : Course p q K J l n s uid T₀ D₀ (view x₀).2.1.2
  data : 0 < n → Stored p q K J l n s uid T₀ D₀
    (view x₀).2.1 (view x₀).2.2.1 (view x₀).2.2.2
  inScope : ∀ i < n, Moor.incoming s uid T₀ D₀ i (i+1) ≤ B' i
  fresh : ∀ i, n ≤ i → i < Ridge.finish p q → ∀ c j v, B' i c j v →
    ∀ u ∈ (T₀ n).chart.dom, uid u ≠ j

structure System (δ : ℝ) (p : Level.Sound N x) (q : Fold.Slot x)
    (K R h S L J l : ℕ) (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (a₁' : Rack.ListAt) (B' : Mem (Mix.Reg F N)) (B₀ : Mix.Form F N)
    (view : A₀ → Index × Bridge.Book F)
    (Inv : ℕ → (ℕ → Station.Node F N) → (ℕ → Stroke F N) → A₀ → Prop)
    (run : Cascade.Act F A₀) : Prop where
  means : Chamber.Means δ p K R h S L J l
  height : 6*(Ridge.finish p q + 1) ≤ S*h
  directory : Directory p q K J l s uid a₁' B'
  read : ∀ {n T₀ D₀ x₀}, Inv n T₀ D₀ x₀ →
    Entry p q K J l h S s uid a₁' B' view n T₀ D₀ x₀
  step : ∀ {o T₀ D₀ x₀ G}, o < Ridge.finish p q → Inv o T₀ D₀ x₀ →
    Moor.Active B₀ (B' o) (Moor.current s uid T₀ o) G →
    ∃ T₁ D₁ x₁ d, Inv (o+1) T₁ D₁ x₁ ∧
      Preserve o T₀ T₁ D₀ D₁ (view x₀).2.1 (view x₁).2.1 ∧
      run ((o,1,G),x₀) x₁ d ∧ 1 ≤ d ∧
      ∀ u, d ≤ price δ K R h S L p q (law D₁) u o 1

theorem Entry.arrivals (v : Entry p q K J l h S s uid a₁' B' view n T₀ D₀ x₀)
    (m : n = o+t) :
    Moor.incoming s uid T₀ D₀ o n ≤ Rack.scope B' o t := by
  rintro c j y ⟨i,w,u,r⟩
  refine ⟨i-o,by omega,?_⟩
  rw [Nat.add_sub_of_le w]
  exact v.inScope i u c j y ⟨i,le_rfl,by omega,r⟩

end NR15.Flag.Aux.Ramp
