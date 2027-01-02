import NR15.Stairs.Advance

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

def deposit (i : ℕ) (deck : Deck F) (m : Maps) (x : Box F) : Deck F :=
  store deck i (m,x)

theorem Tower.push (w : Tower h deck c E (i+1) u O old)
    (p : Birth h i O old D₀ m book₀ P hot cold base stub active flags)
    (s₀ : LogSafe h (E' (i+1)) D₀ m)
    (z₁ : Mapped φ m₀)
    (travel : Move h φ P hot Q g r t)
    (first : r ≤ h.height i) (clock : v+t ≤ h.time e i)
    (q : Enough h c e (i+1) u (v+t)) (q' : Extra h (i+1) E E') :
    Tower h (deposit i deck m₀ (box cold book₀ stub active flags)) e E' i v Q g := by
  refine .step p s₀ ?_ ?_ (travel.more first le_rfl) clock ?_
  · simp only [deposit,store_same]
  · rw [deposit,store_same]; exact z₁
  exact w.adjust (fun j l _ => store_other _ _ (by omega)) q q'

/-- The younger level has spent t time units. An operation that opens that
level can charge t (and no additional time) to its parent. -/
theorem Tower.pop {a₁ : Fin n → Fin n → Prop} {O' : Parent F J n k₀ a₁}
    (w : Tower h deck c E (i+1) (u+t) O old)
    (travel : Move h ψ O old O' f r t)
    (first : r ≤ h.height (i+1)) (data : Mapped ψ m₀)
    (q : Enough h c e (i+1) u v) (q' : Extra h (i+1) E E') :
    Tower h (spin n (i+1) deck m₀) e E' (i+1) v O' f :=
  w.advance travel first data (q.expand t) q'


end NR15.Stairs
