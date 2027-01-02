import NR15.Flag.RampHandoff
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

namespace Public
variable {Q' P' U₀ R₀ : Mix.Reg F N} {a' b' : Mix.Shelf}
    {dir : Bool} {d : ℝ}
    (v : Stored p q K J l n s uid T₀ D₀ T a₀ b₀)
    (height : 6*(Ridge.finish p q + 1) ≤ S*h)
    (ext : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q))
    (inc : Moor.incoming s uid T₀ D₀ o (o+t) ≤ Q)
    (atEnd : o+t = n)
    (init : Moor.current s uid T₀ o ≤ Q)
    (final : Moor.current s uid T₀ n ≤ Q)
    (full : ∀ c, (Mix.get a₁ c).1 ≤ S*Cloth.width K R c)
    (full' : ∀ c, (Mix.get a' c).1 ≤ S*Cloth.width K R c)
    (fit : Cloth.Local S (Ridge.rows p q) b₁)
    (fit' : Cloth.Local S (Ridge.rows p q) b')
    (r₀ : Mix.Orderly a₁)
    (r₁ : Mix.Orderly a')
    (ia : Mix.Indexed a₁ P)
    (a₂ : Mix.Indexed a' P')
    (ib : Mix.Indexed b₁ R₀)
    (b₂ : Mix.Indexed b' Q)

local notation "req₀" => (query T a₀ o t (S*h) dir l)
local notation "input₀" => ((req₀,((a₁,a'),b',b₁),G) : DualPass F)
local notation "value₀" => (Ridge.globalPrice K R p q)
local notation "scope₀" => (Station.Menu.registry s uid n T₀ D₀)

def volume (K R h S : ℕ) (p : Level.Sound N x) (q : Fold.Slot x)
    (X : Debt.Rule) (o t : ℕ) :=
  Cloth.bill S t (Ridge.rows p q false) (Ridge.globalPrice K R p q) (Debt.value X (Ridge.globalPrice K R p q) (K*h) o t)
def fare (δ : ℝ) (K R h S L : ℕ) (p : Level.Sound N x) (q : Fold.Slot x)
    (X : Debt.Rule) (o t : ℕ) :=
  Replay.fee δ (S*h) L (volume K R h S p q X o t)

local notation "cost₀" => (fare δ K R h S L p q (law D₀) o t)
local notation "debt₀" => (Debt.value (law D₀) value₀ (K*h) o t)
include v
theorem atFinish : scope₀ n = Moor.current s uid T₀ n := by
  apply le_antisymm _ (Moor.included v.sequence le_rfl)
  refine (Moor.before v.sequence le_rfl).trans (sup_le le_rfl ?_)
  rintro d i w ⟨j,h,e,_⟩
  omega

include atEnd inc in
theorem reads
    (source : if dir then Moor.current s uid T₀ n ≤ Q else Moor.current s uid T₀ o ≤ Q) :
    scope₀ (firstAt req₀) ≤ Q := by
  cases dir
  · rw [Moor.front (d:=query T a₀ o t (S*h) false l) rfl]
    have u := Moor.before v.sequence (o:=o) (show o ≤ n by omega)
    rw [atEnd] at inc
    exact u.trans (sup_le source inc)
  rw [show firstAt (query T a₀ o t (S*h) true l) = n from atEnd,atFinish v]
  exact source

include atEnd in
theorem writes
    (dest : if dir then R₀ ≤ scope₀ o else R₀ ≤ Moor.current s uid T₀ n) :
    R₀ ≤ scope₀ (lastAt req₀) := by
  cases dir
  · rw [Moor.rear (d:=query T a₀ o t (S*h) false l) rfl]
    change R₀ ≤ scope₀ (o+t)
    rw [atEnd,atFinish v]
    exact dest
  exact dest

include z height ext inc atEnd full full' fit fit' ia a₂ ib b₂ r₀ r₁
theorem double
    (source : if dir then Moor.current s uid T₀ n ≤ Q else Moor.current s uid T₀ o ≤ Q)
    (dest : if dir then R₀ ≤ scope₀ o else R₀ ≤ Moor.current s uid T₀ n)
    (scope : Q ≤ P) (intact : U₀ ≤ P) (finish : P' ≤ U₀ ⊔ R₀)
    (off : Mix.Away U₀ b₁) (old : Mix.Covers B₀ P P G) :
    twoCost δ input₀ cost₀ ∧ Mix.Covers B₀ P' P' (twice input₀) := by
  have f := file (M:=S*h) (dir:=dir) v.toCourse v.toArchive ext inc atEnd.le
  have x₁ := Ridge.external z.dims z.dark r₀ full p q
  have x₂ := Ridge.external z.dims z.dark r₁ full' p q
  have c₁ := v.terms (dir:=dir) (β:=debt₀) z height atEnd.le le_rfl x₁ fit
  have c₂ := v.terms (dir:=dir) (β:=debt₀) z height atEnd.le le_rfl x₂ fit
  exact ⟨f.twoCost c₁ c₂ z.power G (fun c => z.scale.area x₂ fit' c _ _),
    f.double c₁ c₂ ia a₂ ib b₂ (reads v inc atEnd source) le_rfl (writes v atEnd dest)
      scope intact finish off old⟩

end Public
end NR15.Flag.Aux.Ramp
