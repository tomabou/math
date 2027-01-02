import NR15.Flag.FoamArrival
import NR15.Flag.CassetteUpdate
import NR15.Flag.RampCashLeaf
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

open Cassette
variable {B' : Mem (Mix.Reg F N)}

variable {w : Cassette.Record F} {out : Hearth.Seal F} {tag : Cassette.History F}
    {ξ₀ : Mem ℕ} {M₀ : Ids} {d : Bool} {Ψ : ℕ → Dual F (Fin N → F)}
    {Z : TagTree.Array} {S₀ : Finset (Fin N)}

local notation "uid₀" => (fun i : Fin N => ξ₀ i.val)
local notation "arg₀" => ((((n,Level.count x,ξ₀,M₀),w),out,tag) : Cassette.Request F)
local notation "state₀" => (Cassette.add arg₀)
local notation "next₁" => (store T₀ (n+1) C)
local notation "effect₁" => (store D₀ n D)

structure Recorded (p : Level.Sound N x) (q : Fold.Slot x) (K J l n : ℕ)
    (s : Fin N → ℤ) (ξ : Mem ℕ) (B' : Mem (Mix.Reg F N))
    (T₀ : ℕ → Station.Node F N) (D₀ : ℕ → Stroke F N)
    (w : Cassette.Record F) : Prop
    extends Tallied p q K J l n s (fun i => ξ i.val) T₀ D₀ w.1.1 w.1.2.2 where
  present : 0 < n → Foam.Seats s (fun i => ξ i.val) p q (T₀ n) w.1.2.1
  arrivals : ∀ i < n,
    Moor.incoming s (fun i => ξ i.val) T₀ D₀ i (i+1) ≤ B' i

variable (v : Recorded p q K J l n s ξ₀ B' T₀ D₀ w)
    (y : Link p q K J l n s (fun i => ξ₀ i.val) (T₀ n) D V C)
    (j₁ : 0 < n → Joined (T₀ n) (D₀ (n-1)) D)
    (b₂ : n < Ridge.finish p q)
    (brings : Foam.Adds s ξ₀ (T₀ n).chart.dom D (B' n))
    (rows : Foam.Seats s (fun i => ξ₀ i.val) p q C (Foam.seats ξ₀ (Level.count x) M₀))

namespace Recorded
include v
theorem stored (h : 0 < n) :
    Stored p q K J l n s uid₀ T₀ D₀ w.1.1 w.1.2.1 w.1.2.2 :=
  v.toTallied.stored (v.present h)

include y j₁ b₂ brings rows in
theorem next (eq : out.1.1 = (D.entry,V,C.list)) :
    Recorded p q K J l (n+1) s ξ₀ B' next₁ effect₁ state₀ ∧
      Preserve n T₀ next₁ D₀ effect₁ w.1.1 state₀.1.1 := by
  dsimp only [Cassette.add]
  rw [eq]
  have r : Preserve n T₀ next₁ D₀ effect₁ w.1.1 (Ramp.append w.1.1 n D.entry V) := keep
  refine ⟨⟨v.toTallied.next y j₁ b₂,?_,?_⟩,r⟩
  · intro _
    rw [store_same]
    exact rows
  intro i h
  rcases (Nat.lt_succ_iff.mp h).lt_or_eq with g|g
  · rw [← r.incoming g]
    exact v.arrivals i g
  subst i
  exact brings.arrival (by rw [store_other _ _ (Nat.lt_succ_self n).ne]) (store_same ..)

end Recorded
end NR15.Flag.Aux.Ramp
