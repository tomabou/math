import NR15.Flag.MenuIssue
import NR15.Flag.PortServe
import NR15.Flag.MixSlot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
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


structure File (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ)
    (A : ℕ → Node F N) (D : ℕ → Stroke F N)
    (Q : Mix.Reg F N) (U : Set ℕ) (d : Issue F) : Prop where
  valid : Sequence s uid n A D
  addresses : Guard uid n A D U
  offers : Presents s uid n A D d.1.1.1.2
  entries : ∀ i < n, d.1.1.1.1 i = (D i).entry
  rows : ∀ c, Beam.Lists uid s c (A n).chart.dom (Mix.get d.1.2 c)
  range : d.1.1.2.1+d.1.1.2.2 ≤ n
  gates : ∀ i, d.1.1.2.1 ≤ i → i < d.1.1.2.1+d.1.1.2.2 → (D i).demand ≤ d.2.2.2
  active : ∀ i, d.1.1.2.1 ≤ i → i < d.1.1.2.1+d.1.1.2.2 → (D i).side ≤ Q

variable (f : File s uid n A D Q U d)
include f

theorem File.window (a b : Mix.Shelf) (G : Grid F) (c : Bool) :
    Beam.Window s uid c n data₀ fill₀ pin₀ start₀ (Mix.call (((deck d,a),b),G) c).1.1 := by
  refine ⟨f.valid.physical.full,?_,f.range,?_⟩
  · change Beam.Lists uid s c (Beam.fill open₀ (chart₀ n) n n).dom _
    rw [f.valid.physical.final_size le_rfl]
    exact f.rows c
  intro i h
  exact (same (d:=d) (a:=a) (b:=b) (G:=G) (c:=c) h).trans
    (f.entries _ ((Nat.add_lt_add_left h _).trans_le f.range))

theorem File.supply (a b : Mix.Shelf) (G : Grid F) (c : Bool) :
    Supply s uid n A D Q start₀ (Mix.call (((deck d,a),b),G) c) := by
  let x := Mix.call (((deck d,a),b),G) c
  have m : Manifest s uid A D start₀ x :=
    Requests.manifest f.offers (requested d c) f.range
  exact f.addresses.supply m (f.window a b G c) f.valid
    (fun i h => f.gates i h.1 h.2) (fun i h => f.active i h.1 h.2 c)

theorem File.witness (p₀ : Mix.Orderly a)
    (width : ∀ c, ∃ r M L, Replay.Room (Mix.call (((deck d,a),b),G) c) r M L ∧
      Weave.limit list₀ c (Station.effort D c) start₀ len₀ ≤ r) :
    Mix.witnessed s uid n data₀ chart₀ open₀ pin₀ list₀ arms₀ base₀ Q start₀ test₀ := by
  intro c
  obtain ⟨r,M,L,y,w⟩ := width c
  have z := y.quota (u:=1) (a:=(Mix.get a (!c)).1*M) (b:=(M+(Mix.get a (!c)).1)*height₀) (v:=0) (Nat.le_mul_of_pos_left _ (by decide : 0 < 1))
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1))
  exact ⟨_,r,_,_,(f.supply a b G c).trace f.valid (f.window a b G c) (p₀ _) w z⟩

end NR15.Flag.Aux.Station.Menu

