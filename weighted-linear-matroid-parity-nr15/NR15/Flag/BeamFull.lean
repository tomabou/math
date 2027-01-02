import NR15.Flag.BeamSeries
/-! Physical row semantics for an arbitrary contiguous call
and arbitrary simultaneous probes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Beam
open NR53 NR53.Wedge Module NR15.Run NR15.Flag.Ordered
open NR15.Flag.Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {s : Fin N → ℤ} {i j k : Fin N} {u v : ℤ} {T : Set (Fin N)}
    {A B : Fin N → F} {c : Bool}
    {uid : Fin N → ℕ} {row : Ids}
    {φ : Dual F (Fin N → F)}

variable {n t k₀ m o : ℕ} {D : Mem (Sluice.Entry F)}
    {X Y Z : ℕ → Surface F N} {J : ℕ → Fin N}


open Sluice
def readings (uid : Fin N → ℕ) (Z : ℕ → Surface F N)
    (o : ℕ) (Ψ : ℕ → Dual F (Fin N → F)) (t j : ℕ) :=
  addr uid (Ψ j ∘ (Z (o+t)).atRow)

structure Window (s : Fin N → ℤ) (uid : Fin N → ℕ) (c : Bool) (n : ℕ) (D : Mem (Sluice.Entry F))
    (Z : ℕ → Surface F N) (J : ℕ → Fin N) (o : ℕ) (x : Sluice.Job F) : Prop where
  full : Full s uid n D Z J
  rows : Lists uid s c (Z n).dom (Sluice.rows x)
  enough : o+depth x ≤ n
  same : ∀ i < depth x, (path x).2 i = D (o+i)

variable {x : Sluice.Job F} {Ψ : ℕ → Dual F (Fin N → F)}

def Given (s : Fin N → ℤ) (uid : Fin N → ℕ) (c : Bool)
    (Z : ℕ → Surface F N) (o : ℕ) (x : Sluice.Job F) (Ψ : ℕ → Dual F (Fin N → F)) :=
  ∀ j ∈ Tile.names (cols x), ∀ i ∈ (Z (o+time x 0)).dom, want s c i →
    old x j (uid i) = Ψ j ((Z (o+time x 0)).atRow i)

namespace Window
variable (q : Window s uid c n D Z J o x)
include q
theorem live (h : t ≤ depth x) : (Z (o+t)).dom = (Z n).dom :=
  q.full.same _ ((Nat.add_le_add_left h o).trans q.enough)

theorem law (a : 0 < (Sluice.rows x).1) (b : 0 < cap x)
    (l : depth x ≤ cap x)
    (v : min (cols x).1 (Sluice.rows x).1 ≤ cap x * cap x)
    (h : (cols x).1 ≤ m) (w : (Sluice.rows x).1 ≤ m) : Law x m := by
  refine ⟨q.rows.listed,a,⟨fun t => addr uid (Z (o+t)).rate,?_⟩,b,l,v,h,w⟩
  intro t u
  have y : o+t < n := (Nat.add_lt_add_left u o).trans_le q.enough
  dsimp only
  rw [q.same t u,← add_assoc o t]
  exact (q.full.phase _ y).mark q.rows (q.live u.le).symm

theorem walk (b : Given s uid c Z o x Ψ) : Walk x (readings uid Z o Ψ) := by
  intro j h i m
  obtain ⟨i,v,l,rfl⟩ := q.rows.rows m
  rw [readings,at_uid q.rows.unique]
  exact b _ h i (by rw [q.live (by simp [time,move];split <;> omega)];exact v) l

theorem each : Each x (readings uid Z o Ψ) := by
  intro t u j _
  have y : o+t < n := (Nat.add_lt_add_left u o).trans_le q.enough
  rw [q.same t u,readings,readings,← add_assoc o t]
  exact (q.full.phase _ y).stage q.rows (q.live u.le).symm
    (q.full.colored _ y.le) (q.full.colored _ y) _

theorem pin (u : t < depth x) (j : ℕ) :
    read (Sluice.rows x) (readings uid Z o Ψ t j) (((path x).2 t).2.1) =
      probe s c (Ψ j) ((Z (o+t)).atRow (J (o+t))) := by
  have y : o+t < n := (Nat.add_lt_add_left u o).trans_le q.enough
  have p := q.full.phase _ y
  rw [q.same t u,p.tip]
  exact q.rows.read _ (by rw [← q.live u.le];exact p.hub) (q.full.colored _ y.le _ p.hub)

end Window
end NR15.Flag.Aux.Beam

