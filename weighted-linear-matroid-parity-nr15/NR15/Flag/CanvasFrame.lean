import NR15.Flag.MenuPass
/-! A uniform envelope for all mixed rectangular replays.
The order of the colours is reversed on the probe dimension. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} 
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {d : Issue F} {a b : Mix.Shelf} {G : Grid F}
    {Q : Mix.Reg F N} {U : Set ℕ}
local notation "cut₀" => (Prod.fst (Prod.fst d))
local notation "start₀" => (Prod.fst (Prod.snd cut₀))
local notation "len₀" => (Prod.snd (Prod.snd cut₀))
local notation "table₀" => (Prod.fst cut₀)
local notation "test₀" => (((deck d,a),b),G)
local notation "public₀" => (Mix.call test₀ c)
local notation "chart₀" => (Node.chart ∘ A)
local notation "list₀" => (Node.list ∘ A)
local notation "arms₀" => (Node.arms ∘ A)
local notation "base₀" => (Node.base ∘ A)
local notation "open₀" => (Stroke.start ∘ D)
local notation "pin₀" => (Stroke.pivot ∘ D)
local notation "data₀" => (Stroke.entry ∘ D)
local notation "tape₀" => (Lace.events data₀)
local notation "fill₀" => (Beam.fill open₀ (Node.chart (A n)) n)
local notation "height₀" => (Prod.fst (Prod.snd d))
local notation "last₀" => (start₀ + len₀)
local notation "cols₀" => (Prod.fst (Mix.get a (!c)))


namespace Cloth
variable {S α β N₀ R h₀ : ℕ} {r₀ : Bool → ℕ}

def factor (S : ℕ) := 2*S*S
def bill (S m M α β : ℕ) := factor S * (M*(m+1)+α+β)
def width (N R : ℕ) (c : Bool) := if c then R else N

structure Scale (N R h S L : ℕ) : Prop where
  pos : 0 < S
  many : R ≤ N
  radius : R ≤ S*h^2
  levels : logFactor (S*N)+2 ≤ L
structure Model (N R S α : ℕ) (r₀ : Bool → ℕ) (a : Mix.Shelf) : Prop where
  large : ∀ c, r₀ c ≤ r₀ false
  local_size : ∀ c, r₀ c ≤ width N R c
  probe : ∀ c, (Mix.get a c).1 ≤ S*width N R c
  area : ∀ c, (Mix.get a (!c)).1 * r₀ c ≤ S * α
  sorted : Mix.Orderly a
structure Local (S : ℕ) (r₀ : Bool → ℕ) (b : Mix.Shelf) : Prop where
  count : ∀ c, (Mix.get b c).1 ≤ S*r₀ c
structure Frame (S h L : ℕ) (r₀ : Bool → ℕ) (n : ℕ) (A : ℕ → Node F N)
    (D : ℕ → Stroke F N) (d : Issue F) : Prop where
  range : d.1.1.2.1 + d.1.1.2.2 ≤ n
  length : 6*(d.1.1.2.2+1) ≤ S*h
  height : d.2.1 = S*h
  levels : d.2.2.2+1 ≤ L
  positive : ∀ c, 0 < (Mix.get d.1.2 c).1
  rows : ∀ c, (Mix.get d.1.2 c).1 + d.1.1.2.2 + 2 ≤ S*r₀ c
  pages : ∀ c, effort (script d c) ≤ S*r₀ c
  limit : ∀ c, Weave.limit (Node.list ∘ A) c (Station.effort D c)
    d.1.1.2.1 d.1.1.2.2 + 2 ≤ S*r₀ c

variable (σ : Scale N₀ R h₀ S L)
    (P : Model N₀ R S α r₀ a)
    (Q₁ : Local S r₀ b)
    (D₁ : Frame S h₀ L r₀ n A D d)

include σ
theorem Scale.high (c : Bool) : width N₀ R c ≤ N₀ := by
  cases c
  · exact le_rfl
  exact σ.many
theorem Scale.small : S*R ≤ S*h₀*(S*h₀) :=
  (Nat.mul_le_mul_left S σ.radius).trans_eq (by ring)
theorem Scale.factor : S ≤ factor S :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 2) σ.pos)
theorem Scale.cap : S*S ≤ Cloth.factor S :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

include P
theorem Scale.r (c : Bool) : S*r₀ c ≤ S*N₀ :=
  Nat.mul_le_mul_left _ ((P.local_size c).trans (σ.high c))
theorem Scale.w (c : Bool) : (Mix.get a c).1 ≤ S*N₀ :=
  (P.probe c).trans (Nat.mul_le_mul_left _ (σ.high c))
theorem Scale.minimal (c : Bool) :
    min (Mix.get a (!c)).1 (S*r₀ c) ≤ S*h₀*(S*h₀) := by
  refine le_trans ?_ σ.small
  cases c
  · exact (min_le_left _ _).trans (P.probe _)
  exact (min_le_right _ _).trans (Nat.mul_le_mul_left _ (P.local_size _))
theorem Scale.turned (c : Bool) :
    (Mix.get a (!c)).1 * (S*r₀ c) ≤ Cloth.factor S * α := by
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left S (P.area c)).trans
    ((Nat.mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ σ.cap))
theorem Scale.side (c : Bool) :
    (S*r₀ c + (Mix.get a (!c)).1)*(S*h₀) ≤ Cloth.factor S * (N₀*h₀) := by
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add (σ.r P c) (σ.w P (!c)))).trans_eq ?_
  unfold Cloth.factor
  ring

end Cloth
end NR15.Flag.Aux.Station.Menu

