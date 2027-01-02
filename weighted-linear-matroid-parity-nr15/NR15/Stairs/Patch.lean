import NR15.Stairs.Push
import NR15.Stairs.Adjust
import NR15.Stairs.Guided
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

open NR15.Root.Mid NR15.Root.Pivot NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
variable {k₀ : ℕ} {O : Parent F J n k₀ a}
  {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold : Part F n}

variable {deck deck' : Deck F} {m₀ : Maps}

open Pitch
variable {E E' : Mem ℕ} {D D' : I → Act F n} 

theorem Tower.patch (w : Tower h deck c E i u P g)
    (p : Travel h (Equiv.refl _) g f r 0)
    (a₁ : r ≤ h.height i) :
    Tower h deck c E i u P f := by
  cases w with
  | empty v => exact .empty v
  | step made safe slot pos travel clock older =>
    exact .step made safe slot pos ((travel.trans (Move.local_step p)).more
      (max_le le_rfl a₁) le_rfl) clock older

theorem Tower.space (w : Tower h deck c E (i+1) u P g)
    (z : h.Valid) (fr : Fresh h.P h.d c) (st : Stowed g h.N h.H h.a h.b k₀)
    (q : P.now g.shape g.owner g.fees (signs g.bits) book₀ m D) :
    Margin g.shape g.chart (h.height i+1) := by
  by_cases d : i < h.d
  · have a := (w.usable z fr d).high
    have b := (z.free fr d).1
    intro l α e
    obtain ⟨j,t,v⟩ := a l α e
    exact ⟨j,t,by omega⟩
  intro l α e
  obtain ⟨j,t⟩ := Ledger.site_nonempty st.ok.tape.clean.build e
  exact ((w.bare (by omega)).clear q j (e.below t)).elim


end NR15.Stairs
