import NR15.Flag.RampBand
import NR15.Flag.RampCurrent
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

structure Stored (p : Level.Sound N x) (q : Fold.Slot x) (K J l n : ℕ)
    (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (T₀ : ℕ → Station.Node F N) (D₀ : ℕ → Stroke F N) (T : Tape F)
    (a₀ b₀ : Mix.Shelf) : Prop
    extends Course p q K J l n s uid T₀ D₀ T.2, Archive s uid n T₀ D₀ T a₀ where
  width : ∀ c, (Mix.get a₀ c).1 ≤ Ridge.rows p q c
  pos : ∀ c, 0 < (Mix.get a₀ c).1
  same : Mix.Same b₀ (Mix.Pack.shelf (n,Station.Node.list ∘ T₀))

variable (v : Stored p q K J l n s uid T₀ D₀ T a₀ b₀)
    (z : Chamber.Means δ p K R h S L J l)
    (height : 6*(Ridge.finish p q + 1) ≤ S*h)
    (ext : ∀ i, uid i ∉ Zone.arms K (Ridge.rank p q))
    (inc : Moor.incoming s uid T₀ D₀ o (o+t) ≤ H)
    (a₂ : o+t ≤ n)
    (fee : Debt.value (law D₀) α (K*h) o t ≤ β)
    (fit : Cloth.Model K R S α (Ridge.rows p q) a₁)
    {dir : Bool}

local notation "bill₀" => (Cloth.bill S t (Ridge.rows p q false) α β)
local notation "base₀" => (query T a₀ o t (S*h) dir l)
local notation "all₀" => (Mix.union a₀ b₀)

namespace Stored
include v
theorem size (c : Bool) (scale : 36*J+12 ≤ S) :
    (Mix.get b₀ c).1 ≤ S*Ridge.rows p q c := by
  rw [v.same.size c Mix.classify_orderly]
  refine (Mix.cabinet_size (v.sequence.flags c) le_rfl).trans
    ((v.limits.atStart (d:=query T a₀ 0 n 0 false l) le_rfl).trans ?_)
  exact Nat.mul_le_mul_right _ (by omega)

include z in
theorem localBound : Cloth.Local S (Ridge.rows p q) all₀ := by
  constructor
  intro c
  rw [(v.same.add a₀).size c Mix.owners_orderly]
  exact (localSize v.toCourse z.toPrice v.width le_rfl).count c

include z height a₂ fee fit in
theorem terms (u : Cloth.Local S (Ridge.rows p q) b₁) :
    Terms n T₀ D₀ base₀ a₁ b₁ α (K*h) (Cloth.factor S) L bill₀ :=
  z.scale.terms fit u (Ramp.frame v.toCourse z.toPrice a₂ v.width height v.pos) fee

include ext
theorem avoids
    (off : ∀ c j u, P c j u → (∀ i ∈ (T₀ n).chart.dom, uid i ≠ j) ∧
      j ∉ Zone.arms K (Ridge.rank p q)) :
    Mix.Away P all₀ := by
  intro c j u l d e
  have f := off c j u l
  rcases Mix.union_mem.mp e with h|h
  · obtain ⟨i,r⟩ := (v.rows d).named _ h
    exact f.1 _ (((v.rows d).covered i).mp (by rw [r];exact h)).1 r
  have k := (Mix.Pack.name (n,Station.Node.list ∘ T₀)).mp ((v.same.equal _ _).mp h)
  exact f.2 ((v.reserve.control ext).live le_rfl k)

include inc z height fee fit
local notation "active₀" => (Moor.Active B₀ (H ⊔ P) (Moor.current s uid T₀ o) G)
local notation "input₀" => ((query T a₀ o t (S*h) false l,(a₁,all₀),G) : Single F)
theorem pass (reach : o+t = n)
    (future : Mix.Indexed a₁ P)
    (off : Mix.Away P all₀)
    (start : active₀) :
    oneCost δ input₀ (Replay.fee δ (S*h) L bill₀) ∧
      Moor.Active B₀ P (Moor.current s uid T₀ n) (once input₀) := by
  have f := Ramp.file (M:=S*h) (dir:=false) v.toCourse v.toArchive ext inc reach.le
  have r := v.terms (dir:=false) z height reach.le fee fit (v.localBound z)
  refine ⟨f.oneCost r z.power G,?_⟩
  exact Moor.passed f r rfl reach future (Moor.indexed f v.same)
    (show Moor.incoming s uid T₀ D₀ o n ≤ H from reach ▸ inc) le_rfl off start

end Stored
end NR15.Flag.Aux.Ramp
