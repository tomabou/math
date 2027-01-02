import NR15.Flag.MenuWhite
import NR15.Flag.DeckDomain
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


abbrev Black := Deck.Input × ℕ × Mem ℕ
def keep (c f : Bool) (x : Black) (j : ℕ) :=
  (!c || (Deck.row x.1 j).1.2.1) && (f || decide (j ≠ x.2.1))
def remaining (c f : Bool) (x : Black) :=
  Stack.takeIf (keep c f x) x.1.1 x.1.1.1
def topics (x : Black × Ids) : Ids :=
  (x.2.1,tab 0 x.2.1 (fun j => (Deck.row x.1.1 (x.2.2 j)).1.1))
def shelf (f : Bool) (x : Black) :=
  (topics (x,remaining false f x),topics (x,remaining true f x))
def dest (x : Black) (j : ℕ) := (Deck.row x.1 (x.1.1.2 j)).1.1
def black (F : Type) [Field F] (x : Black) : Page F :=
  ((false,shelf true x,shelf false x),scatter x.1.1.1 (dest x)
    (fun j => Lace.relayAt F (x.2.2 (dest x j))) (fun _ => zero F))

variable {y : Black} {f : Bool}
theorem black_get :
    select (black F y) back c f = topics (y,remaining c f y) := by
  cases back <;> cases c <;> cases f <;> rfl
theorem black_size (x : Black) (back c f : Bool) :
    (select (black F x) back c f).1 ≤ x.1.1.1 := by
  rw [black_get]
  exact Stack.take_len _ _ _

theorem black_mem :
    i ∈ Tile.names (select (black F y) back c f) ↔
      ∃ j ∈ Tile.names y.1.1, (c = false ∨ (Deck.row y.1 j).1.2.1 = true) ∧
        (f = true ∨ j ≠ y.2.1) ∧ (Deck.row y.1 j).1.1 = i := by
  have a : ∀ j, j ∈ Tile.names (remaining c f y) ↔ j ∈ Tile.names y.1.1 ∧
      (c = false ∨ (Deck.row y.1 j).1.2.1 = true) ∧ (f = true ∨ j ≠ y.2.1) := by
    intro j
    rw [Tile.names,remaining,Stack.contents,mem_filter]
    simp [keep,Tile.names]
  rw [black_get]
  constructor
  · intro v
    obtain ⟨k,h,rfl⟩ := mem_image.mp v
    obtain ⟨u,d,g⟩ := (a ((remaining c f y).2 k)).mp (mem_image.mpr ⟨k,h,rfl⟩)
    exact ⟨_,u,d,g,(tab_in 0 (fun j => (Deck.row y.1 ((remaining c f y).2 j)).1.1)
      (mem_range.mp h)).symm⟩
  rintro ⟨j,h,e,d,rfl⟩
  obtain ⟨k,r,rfl⟩ := mem_image.mp ((a j).mpr ⟨h,e,d⟩)
  exact mem_image.mpr ⟨k,r,tab_in 0 (fun j => (Deck.row y.1 ((remaining c f y).2 j)).1.1) (mem_range.mp r)⟩

theorem black_item (h : i ∈ Tile.names y.1.1) :
    (black F y).2 (Deck.row y.1 i).1.1 = Lace.relayAt F (y.2.2 (Deck.row y.1 i).1.1) := by
  obtain ⟨k,g,rfl⟩ := mem_image.mp h
  exact scatter_on (dest:=dest y) (f:=fun j => Lace.relayAt F (y.2.2 (dest y j)))
    (mem_range.mp g) (fun _ _ e => congrArg (Lace.relayAt F ∘ y.2.2) e.symm)

end NR15.Flag.Aux.Station.Menu

