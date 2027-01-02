import NR15.Flag.RampRota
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

variable {a₀ a₁ b₁ ξ ξ₁ : Mix.Shelf} {H P Q : Mix.Reg F N}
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

variable {pick : Fold.Slot x → Fin N} {shelf : Rack.ListAt}
    {c : Bool} {e₁ : Fin N → F}
    {A₀ : Type} {view : A₀ → Bridge.Index × Bridge.Book F} {x₀ : A₀}


variable {t₀ : Fold.Slot x → ℕ} {clock₀ : ℕ}
    (age : Clock p t₀ clock₀) (dims : N ≤ K)
    (beat : Beat p q q₀ d n)
local notation "bin₀" => (address K p t₀)


def budgetAt (p : Level.Sound N x) (q : Fold.Slot x) (K : ℕ)
    (t : Fold.Slot x → ℕ) (n w : ℕ) :=
  if n < Ridge.finish p q ∧ paleAt p q n = false then
    Zone.openAt K (address K p t (slotAt p q n))
  else w

def refill (p : Level.Sound N x) (q : Fold.Slot x) (K : ℕ)
    (t : Fold.Slot x → ℕ) (n : ℕ) (E : Pullback F N)
    (b : Chamber.Cell F N m) :=
  (Chamber.node x E b).fund (budgetAt p q K t n b.limit)

local notation "after₀" => (refill p q K t₀ (n+1) E b)

theorem at_heavy (u : Beat p q q₀ false n) :
    budgetAt p q K t₀ n k = Zone.openAt K (bin₀ q₀) := by
  rw [budgetAt,ite_eq_left ⟨u.bound,u.phase⟩,u.loc]

theorem at_pale (u : Beat p q q₀ true n) :
    budgetAt p q K t₀ n k = k := by
  simp [budgetAt,u.phase]

theorem at_finish (q : Fold.Slot x) :
    budgetAt p q K t₀ (Ridge.finish p q) k = k := by simp [budgetAt]

include beat age dims
theorem funded (w : k ≤ Zone.endAt K (bin₀ q₀)) :
    k ≤ budgetAt p q K t₀ (n+1) k := by
  rw [budgetAt]
  split
  next h =>
    have f := actual h.1
    rw [h.2] at f
    rcases f.locate_prev (Nat.succ_pos _) with ⟨h,_⟩|⟨_,r₁,i,g⟩
    · contradiction
    have a := beat.unique g
    rw [a.1] at w
    refine w.trans ((age.before dims (age.earlier i.1)).trans ?_)
    unfold Zone.openAt Zone.start Zone.mark;omega
  exact le_rfl

theorem fitted (w : b.limit ≤ Zone.endAt K (bin₀ q₀))
    (e : EqualIn B (Chamber.node x E a)) :
    Fit x E B a b after₀ := ⟨e,funded age dims beat w,rfl⟩

end NR15.Flag.Aux.Ramp
