import NR15.Flag.MenuGiven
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


abbrev White (F : Type) := ((ℕ × ℕ) × Mem (Pale.Batch.Fix F)) × Mem ℕ × Sluice.Entry F

def vacant : Ids := (0,fun _ => 0)
def blocks (x : White F) : Mix.Shelf :=
  ((x.1.1.1,tab 0 x.1.1.1 (x.1.1.2+·)),vacant)
def white (x : White F) : Page F :=
  ((true,blocks x,blocks x),scatter x.1.1.1 (x.1.1.2+·)
    (fun j => Lace.pair x.2.1 x.2.2 (x.1.2 j)) (fun _ => zero F))

variable {y : White F} {f : Bool}
theorem white_mem :
    i ∈ Tile.names (select (white y) back c f) ↔
      back = false ∧ c = false ∧ ∃ j < y.1.1.1, y.1.1.2+j = i := by
  have g : Tile.names (blocks y).1 = (range y.1.1.1).image (y.1.1.2+·) :=
    image_congr (fun _ h => tab_in 0 _ (mem_range.mp h))
  cases back <;> cases c <;>
    simp [select,white,Mix.get,Tile.names,vacant,blocks] at g ⊢
  simpa using (congrArg (i ∈ ·) g).to_iff

theorem white_item (w : j < y.1.1.1) :
    (white y).2 (y.1.1.2+j) = Lace.pair y.2.1 y.2.2 (y.1.2 j) :=
  scatter_on (dest:=(y.1.1.2+·)) w (fun _ _ h =>
    congrArg (fun j => Lace.pair y.2.1 y.2.2 (y.1.2 j)) (Nat.add_left_cancel h).symm)

theorem white_size (y : White F) (back c f : Bool) :
    (select (white y) back c f).1 ≤ y.1.1.1 := by
  cases back <;> cases c <;>
    simp [select,white,Mix.get,vacant,blocks]

theorem paid_white {d : ι → White F} (h₀ : Budget T)
    (p₀ : ∀ i, ((d i).1.1.1:ℝ) ≤ T i) :
    Paid F d (white ∘ d) T := by
  let f (w : White F × ℕ) := w.1.1.1.2 + w.2
  let g (w : White F × ℕ) := Lace.pair w.1.2.1 w.1.2.2 (w.1.1.2 w.2)
  have y := (Fixed.var (F:=F) (X:=White F)).fst.fst.fst
  have r : Fixed F f := by unfold f;circuit
  have z : Paid F d (blocks ∘ d) T :=
    ((y.paid d h₀).pair (y.payTab (Fixed.num 0) r d h₀ p₀)).pair
      ((show Fixed F (fun _ : White F => vacant) by circuit).paid d h₀)
  have u : Fixed F g := by unfold g;circuit
  exact (((Fixed.bit true).paid d h₀).pair (z.pair z)).pair
    (pay_scatter y r u (b:=fun _ _ => zero F)
      (by apply Fixed.empty;circuit) h₀ p₀)

end NR15.Flag.Aux.Station.Menu

