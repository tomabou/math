import NR15.Flag.RampPublic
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
    {N K J m M n t i j k l h r o L S R : ℕ}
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


namespace Pocket
variable {C₀ C₁ : Bundle.Packet}
    (y : Directory p q K J l s uid a₁' B')
    (e : Stored p q K J l n s uid T₀ D₀ T a₀ b₀)

local notation "rows₀" => (Ridge.rows p q)
local notation "end₀" => (Ridge.finish p q)
local notation "all₀" => (Rack.unionAt (a₁',0,end₀))
local notation "first₀" => (Mix.armShelf C₀)
local notation "last₀" => (Mix.armShelf C₁)

def input (b : Mix.Shelf) (a : Bundle.Packet) (s : Rack.ListAt) (n : ℕ) :=
  Mix.union b (Mix.union (Mix.armShelf a) (Rack.unionAt (s,0,n)))
def output (b : Mix.Shelf) (a : Bundle.Packet) := Mix.union b (Mix.armShelf a)

theorem arm (X : Bundle.Packet) (c : Bool) :
    (Mix.get (Mix.armShelf X) c).1 = #(Bundle.pool X c) := by
  have h : Mix.simple (Mix.get (Mix.armShelf X) c) := Mix.classify_orderly _
  have e : Tile.names (Mix.get (Mix.armShelf X) c) = Bundle.pool X c :=
    Finset.ext (fun _ => Mix.armShelf_mem X)
  rw [← h.card,e]

theorem joined (A B : Mix.Shelf) (c : Bool) :
    (Mix.get (Mix.union A B) c).1 ≤ (Mix.get A c).1 + (Mix.get B c).1 := by
  rw [Mix.at_union]
  exact Mix.together_size

include y
theorem measured :
    Rack.BatchBound p q a₁' 0 end₀ :=
  ⟨fun i h => y.small _ (by rw [Nat.zero_add]; exact h)⟩

theorem terms (c : Bool) :
    Mix.tally (Rack.batch (a₁',0,end₀) c) ≤ 108*rows₀ c := by
  have l := band_le (o:=0) (t:=Ridge.finish p q) (p:=p) (q:=q) (by rw [Nat.zero_add]) c
  exact ((measured y).price c).trans (by omega)

theorem probes (c : Bool) : (Mix.get all₀ c).1 ≤ 108*rows₀ c := by
  have l := band_le (o:=0) (t:=Ridge.finish p q) (p:=p) (q:=q) (by rw [Nat.zero_add]) c
  exact ((measured y).size c).trans (by omega)

theorem records :
    Mix.Records all₀ (Rack.scope B' 0 end₀) := by
  exact Rack.records (fun i h => y.records _ (by rw [Nat.zero_add]; exact h))

include e z
theorem fit (size : ∀ c, #(Bundle.pool C₀ c) ≤ 2*rows₀ c) :
    Cloth.Local S rows₀ (input a₀ C₀ a₁' end₀) := by
  constructor
  intro c
  have g : 111 ≤ S := by have := z.work;have := z.level;omega
  refine (joined _ _ c).trans ((Nat.add_le_add (e.width c) (joined _ _ c)).trans
    (le_trans ?_ (Nat.mul_le_mul_right _ g)))
  rw [arm]
  have := probes y c
  have := size c
  omega

omit y in
theorem room (size : ∀ c, #(Bundle.pool C₁ c) ≤ rows₀ c) :
    Cloth.Local S rows₀ (output a₀ C₁) := by
  constructor
  intro c
  have g : 2 ≤ S := by have := z.level;omega
  refine (joined _ _ c).trans (le_trans ?_ (Nat.mul_le_mul_right _ g))
  rw [arm]
  have := size c
  have := e.width c
  omega

end Pocket
end NR15.Flag.Aux.Ramp
