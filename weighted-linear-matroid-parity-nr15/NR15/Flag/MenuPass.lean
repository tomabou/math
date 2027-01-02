import NR15.Flag.MenuTerms
import NR15.Flag.MenuMotion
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


variable {α β : ℕ} {B₀ : Mix.Form F N} {P₀ P₁ Q₀ R₀ U₀ : Mix.Reg F N}
    {a' b' : Mix.Shelf}
    (f : File s uid n A D Q U d)
    (t₀ : Terms n A D d a b α β u L K)
    (t₁ : Terms n A D d a' b α β u L K)

include t₀
theorem Terms.available (g : 0 < δ) (j : i ≤ K) :
    (i:ℝ) ≤ Replay.fee δ height₀ L K := by
  obtain ⟨M,r,_,p,_⟩ := t₀.rates false
  have e := p (fun _ _ => 0)
  exact Replay.fee_ge g ((Nat.mul_pos (by decide : 0 < 6) (Nat.succ_pos _)).trans_le e.depth)
    ((Nat.succ_pos _).trans_le e.tests) j

include f
theorem File.oneCost (g : 0 < δ) (G : Grid F) :
    oneCost δ (d,(a,b),G) (Replay.fee δ height₀ L K) :=
  ⟨f.priced t₀ G g,fun c => t₀.available g (t₀.recipe c)⟩

theorem File.single (x₀ : Mix.Indexed a P₀) (y₀ : Mix.Indexed b R₀)
    (o₀ : registry s uid n A D (firstAt d) ≤ Q₀) (q₀ : Q ≤ Q₀)
    (r₀ : R₀ ≤ registry s uid n A D (lastAt d))
    (g : Mix.Covers B₀ P₀ Q₀ G) :
    Mix.Covers B₀ P₀ R₀ (once (d,(a,b),G)) :=
  Mix.legal.apply (f.legal t₀ G x₀.records o₀ q₀ r₀) x₀ y₀ g

include t₁
theorem File.twoCost (g : 0 < δ) (G : Grid F)
    (h : ∀ c, Mix.area a' b' c ≤ K) :
    twoCost δ (d,((a,a'),b',b),G) (Replay.fee δ height₀ L K) :=
  ⟨⟨f.priced t₀ G g,f.priced t₁ _ g,fun c => t₀.available g (h c)⟩,
    fun c => t₀.available g (t₀.recipe c)⟩

theorem File.double (x₀ : Mix.Indexed a P₀) (x₁ : Mix.Indexed a' P₁)
    (y₀ : Mix.Indexed b R₀) (y₁ : Mix.Indexed b' Q₀)
    (o₀ : registry s uid n A D (firstAt d) ≤ Q₀) (q₀ : Q ≤ Q₀)
    (r₀ : R₀ ≤ registry s uid n A D (lastAt d))
    (scope : Q₀ ≤ P₀) (intact : U₀ ≤ P₀) (finish : P₁ ≤ U₀ ⊔ R₀)
    (off : Mix.Away U₀ b)
    (g : Mix.Covers B₀ P₀ P₀ G) :
    Mix.Covers B₀ P₁ P₁ (twice (d,((a,a'),b',b),G)) :=
  Mix.twice_valid (x:=ticket (d,((a,a'),b',b),G)) g x₀ x₁ y₁ y₀ scope intact finish off
    (f.legal t₀ G x₀.records o₀ q₀ r₀)
    (f.legal t₁ _ x₁.records o₀ q₀ r₀)

end NR15.Flag.Aux.Station.Menu

