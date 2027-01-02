import NR15.Flag.RampHandoff
import NR15.Flag.RampWork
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

theorem passOver (st : Inv (o+t) T₁ D₁ x₁)
    (g : o+(t+n) ≤ Ridge.finish p q) (b : (t+n)/2=t) (a : 0 < t)
    (w : Moor.Active B₀ (Rack.scope B' o (t+n)) (Moor.current s uid T₁ o) G) :
    ∃ G', Bridge.move view δ ((o,t+n,G),x₁) G' (toll₀ (law D₁) o t n) ∧
      Moor.Active B₀ (Rack.scope B' (o+t) n) (Moor.current s uid T₁ (o+t)) G' := by
  have r := v.read st
  have u : ∀ i < n, o+t+i < Ridge.finish p q := fun i h => by omega
  have y : Rack.BatchBound p q a₁' (o+t) n :=
    ⟨fun i h => v.directory.small _ (u _ h)⟩
  have z := v.directory.consistent (o+t) n (by omega)
  obtain ⟨G',m,k⟩ := Bridge.handoff v.means (r.data (by omega)) v.height
    v.directory.external (r.arrivals (o:=o) rfl) y
    (fun i h => v.directory.records _ (u i h)) z
    (fun c j y m => by
      obtain ⟨i,h,e⟩ := m
      exact ⟨r.fresh _ (Nat.le_add_right _ _) (u i h) _ _ _ e,
        v.directory.avoids _ (u i h) _ _ _ e⟩)
    g b w
  refine ⟨G',?_,k⟩
  unfold Bridge.move
  rw [show view x₁ = ((a₁',S*h,l),(view x₁).2) from Prod.ext r.index rfl]
  exact m

theorem transfer (start : Inv o T₀ D₀ x₀) (mid : Inv (o+t) T₁ D₁ x₁)
    (u : Preserve o T₀ T₁ D₀ D₁ (view x₀).2.1 (view x₁).2.1)
    (g : o+(t+n) ≤ Ridge.finish p q) (b : (t+n)/2=t) (a : 0 < t)
    (w : Moor.Active B₀ (Rack.scope B' o (t+n)) (Moor.current s uid T₀ o) G) :
    ∃ G', Bridge.move view δ ((o,t+n,G),x₁) G' (toll₀ (law D₁) o t n) ∧
      Moor.Active B₀ (Rack.scope B' (o+t) n) (Moor.current s uid T₁ (o+t)) G' := by
  rw [u.current le_rfl (v.read start).course (v.read mid).course (Nat.le_add_right _ _)] at w
  exact v.passOver mid g b a w

end System
end NR15.Flag.Aux.Ramp
