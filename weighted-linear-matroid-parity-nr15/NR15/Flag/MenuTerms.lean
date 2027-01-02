import NR15.Flag.MenuWindow
import NR15.Flag.ReplaySharp
import NR15.Flag.MenuBill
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


def firstAt (d : Issue F) := if d.2.2.1 then d.1.1.2.1+d.1.1.2.2 else d.1.1.2.1
def lastAt (d : Issue F) := if d.2.2.1 then d.1.1.2.1 else d.1.1.2.1+d.1.1.2.2

def registry (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ)
    (A : ℕ → Node F N) (D : ℕ → Stroke F N) (t : ℕ) : Mix.Reg F N :=
  Mix.localReg s uid (Beam.fill (Stroke.start ∘ D) (A n).chart n t)
    (Node.list ∘ A) (Node.arms ∘ A) t

structure Terms (n : ℕ) (A : ℕ → Node F N) (D : ℕ → Stroke F N)
    (d : Issue F) (a : Mix.Shelf) (b : Mix.Shelf) (α β u L K : ℕ) : Prop where
  sorted : Mix.Orderly a
  length : d.1.1.2.1+d.1.1.2.2 ≤ n
  areas : ∀ c, Mix.area a b c ≤ K
  recipe : ∀ c, effort (script d c) ≤ K
  rates : ∀ c, ∃ M r, let m := d.1.1.2.2; let w := (Mix.get a (!c)).1
    Weave.limit (Node.list ∘ A) c (Station.effort D c) d.1.1.2.1 m ≤ r ∧
    (∀ G : Grid F, Replay.Room (Mix.call (((deck d,a),b),G) c) r M L) ∧
    w*M ≤ u*α ∧ (M+w)*d.2.1 ≤ u*β ∧ M*(m+1) ≤ K ∧ w*M ≤ K
  debt : u*Debt.value (Pulse.rule (Lace.events (Stroke.entry ∘ D)))
    α β d.1.1.2.1 d.1.1.2.2 ≤ K

variable {α β : ℕ} {B₀ : Mix.Form F N} {P₀ Q₀ R₀ : Mix.Reg F N}
    (f : File s uid n A D Q U d)
    (t₀ : Terms n A D d a b α β u L K)
include f t₀

theorem File.legal (G : Grid F)
    (p : Mix.Records a P₀)
    (o₀ : registry s uid n A D (firstAt d) ≤ Q₀)
    (q₀ : Q ≤ Q₀)
    (r₀ : R₀ ≤ registry s uid n A D (lastAt d)) :
    Mix.legal B₀ P₀ Q₀ R₀ (((deck d,a),b),G) := by
  have v : Mix.witnessed s uid n data₀ chart₀ open₀ pin₀ list₀ arms₀ base₀ Q
      start₀ (((deck d,a),b),G) := by
    apply f.witness t₀.sorted
    intro c
    obtain ⟨M,r,w,y,_⟩ := t₀.rates c
    exact ⟨r,M,L,y G,w⟩
  apply v.legal (o₀:=firstAt d) (o₁:=lastAt d) p _ _ o₀ q₀ r₀
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem File.priced (G : Grid F) (g : 0 < δ) :
    Mix.priced δ (((deck d,a),b),G) (Replay.fee δ height₀ L K) := by
  intro c
  obtain ⟨M,r,w,y,e,z,t,v⟩ := t₀.rates c
  have h := y G
  have room := h.quota (v:=0) e z
  exact ⟨h.sharp (f.window a b G c) (f.valid.flags c)
      (t₀.sorted _) w le_rfl g e z t v t₀.debt le_rfl,
    Replay.fee_ge g room.positive room.words.pos (t₀.areas c)⟩

end NR15.Flag.Aux.Station.Menu

