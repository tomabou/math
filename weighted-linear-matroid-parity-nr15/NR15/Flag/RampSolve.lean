import NR15.Flag.RampTransfer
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

namespace System
variable (v : System δ p q K R h S L J l s uid a₁' B' B₀ view Inv run)
include v

local notation "cost₀" => (price δ K R h S L p q)
local notation "toll₀" => (toll δ K R h S L p q)
local notation "act₀" => (Cascade.Solve run (Bridge.move view δ))

theorem simple (start : Inv o T₀ D₀ x₀) (t₀ : t ≤ 1)
    (g : o+t ≤ Ridge.finish p q)
    (w : Moor.Active B₀ (Rack.scope B' o t) (Moor.current s uid T₀ o) G) :
    ∃ T₁ D₁ x₁, Inv (o+t) T₁ D₁ x₁ ∧
      Preserve o T₀ T₁ D₀ D₁ (view x₀).2.1 (view x₁).2.1 ∧
      act₀ ((o,t,G),x₀) x₁ (cost₀ (law D₁) u o t) := by
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp t₀) with e|e
  · subst t
    exact ⟨T₀,D₀,x₀,start,Preserve.same,.nil o G x₀ (price_one v.means)⟩
  subst t
  rw [Rack.scope_one] at w
  obtain ⟨T₁,D₁,x₁,d,h,b,m,a,f⟩ := v.step g start w
  exact ⟨T₁,D₁,x₁,h,b,.one m a (f u)⟩

theorem solve (start : Inv o T₀ D₀ x₀) (length : t ≤ 2^u)
    (g : o+t ≤ Ridge.finish p q)
    (w : Moor.Active B₀ (Rack.scope B' o t) (Moor.current s uid T₀ o) G) :
    ∃ T₁ D₁ x₁, Inv (o+t) T₁ D₁ x₁ ∧
      Preserve o T₀ T₁ D₀ D₁ (view x₀).2.1 (view x₁).2.1 ∧
      act₀ ((o,t,G),x₀) x₁ (cost₀ (law D₁) u o t) := by
  induction u generalizing o t T₀ D₀ x₀ G with
  | zero => exact v.simple start (by simpa using length) g w
  | succ u ih =>
    rcases le_or_gt t 1 with h|h
    · exact v.simple start h g w
    rw [pow_succ] at length
    let m := t/2
    let n := t-t/2
    have e : m+n = t := by unfold m n;omega
    have h₁ : 0 < m := by unfold m;omega
    have h₂ : 0 < n := by unfold n;omega
    have e₁ : m ≤ 2^u := by unfold m;omega
    have e₂ : n ≤ 2^u := by unfold n;omega
    have r := w
    rw [← e,Rack.scope_add] at r
    obtain ⟨T₁,D₁,x₁,b₁,c₁,g₁⟩ := ih start e₁ (by omega) (r.subset le_sup_left)
    have r' := w
    rw [← e] at r'
    obtain ⟨G',d,k⟩ := v.transfer start b₁ c₁ (n:=n) (by omega) (by rw [e]) h₁ r'
    obtain ⟨T₂,D₂,x₂,b₂,c₂,g₂⟩ := ih b₁ e₂ (by omega) k
    refine ⟨T₂,D₂,x₂,by rwa [← e,← Nat.add_assoc],c₁.trans c₂ (Nat.le_add_right _ _),?_⟩
    have u₁ : 1 ≤ toll₀ (law D₁) o m n := toll_one v.means
    have f := price_fork (q:=q) (u:=u) v.means
      (c₂.law (o:=o) (t:=m) le_rfl) h₂
    rw [e] at f d
    exact .fork h g₁ d u₁ g₂ f

end System
end NR15.Flag.Aux.Ramp
