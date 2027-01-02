import NR15.Flag.FoamSeats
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

open Foam
variable {B' : Mem (Mix.Reg F N)}

structure Tallied (p : Level.Sound N x) (q : Fold.Slot x) (K J l n : ℕ)
    (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (T₀ : ℕ → Station.Node F N) (D₀ : ℕ → Stroke F N) (T : Tape F)
    (b₀ : Mix.Shelf) : Prop
    extends Course p q K J l n s uid T₀ D₀ T.2 where
  entries : ∀ i < n, T.1 i = (D₀ i).entry
  same : Mix.Same b₀ (Mix.Pack.shelf (n,Station.Node.list ∘ T₀))

variable (v : Tallied p q K J l n s uid T₀ D₀ T b₀)
    (w : Link p q K J l n s uid (T₀ n) D V C)
    (j₁ : 0 < n → Joined (T₀ n) (D₀ (n-1)) D)
    (b₂ : n < Ridge.finish p q)

local notation "next₁" => (store T₀ (n+1) C)
local notation "effect₁" => (store D₀ n D)
local notation "tape₁" => (append T n (Stroke.entry D) V)
local notation "archive₁" => (Mix.extendShelf (b₀,Station.Node.list C))

namespace Tallied

include v
theorem stored (u : Foam.Seats s uid p q (T₀ n) a₀) :
    Stored p q K J l n s uid T₀ D₀ T a₀ b₀ :=
  ⟨v.toCourse,⟨v.entries,u.rows⟩,u.width,u.pos,v.same⟩

include w j₁ b₂ in
theorem next :
    Tallied p q K J l (n+1) s uid next₁ effect₁ tape₁ archive₁ := by
  have r : Preserve n T₀ next₁ D₀ effect₁ T tape₁ := keep
  refine ⟨v.toCourse.next w j₁ b₂,?_,?_⟩
  · intro i h
    rcases (Nat.lt_succ_iff.mp h).lt_or_eq with g|g
    · rw [← r.event i g,← r.effect i g]
      exact v.entries i g
    subst i
    simp [append]
  have a := Mix.extendShelf_same (r.shelf v.same)
  simpa only [Function.comp_apply,store_same] using a

theorem arm_size (d : Bool) (b : 36*J+12 ≤ S) :
    (Mix.get b₀ d).1 ≤ S*Ridge.rows p q d := by
  rw [v.same.size d Mix.classify_orderly]
  refine (Mix.cabinet_size (v.sequence.flags d) le_rfl).trans
    ((v.limits.atStart (d:=query T b₀ 0 n 0 false l) le_rfl).trans ?_)
  exact Nat.mul_le_mul_right _ (by omega)

end Tallied
end NR15.Flag.Aux.Ramp
