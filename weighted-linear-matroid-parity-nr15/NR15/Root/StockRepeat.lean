import NR15.Root.StockFresh

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault Carrier Port
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {z₀ z₁ : Notes F} {p₀ q₀ k₀ : ℕ}

variable (w : Record M W U o a rank γ id v y₀)
include w

variable (w' : Record M W Z o b rank γ id v y₁)
  (u : U ⊆ Z) (r : Slots.Weak rank a b)
  (bs : Admissible rank o a (W \ U) id γ v y₀ D₀)
include w' u r bs

theorem Record.next_base (d : Port.base D₁ = Port.base D₀) :
    Admissible rank o b (W \ Z) id γ v y₁ D₁ := by
  unfold Admissible
  rw [d]
  refine ⟨⟨_,w'.dark.2⟩,fun _ _ y _ z => w'.room' _ (y.1 z),bs.blank,?_⟩
  intro i S c t x m h
  have n := permit_mono w.first r (sdiff_subset_sdiff (Subset.refl W) u) c
  apply bs.off i S n _ x m h
  rw [w.dark.2.1]
  rw [w'.dark.2.1] at t
  obtain ⟨_,y,v,rfl,_⟩ := c
  rcases in_stock.mp v with q|q
  · intro d
    obtain ⟨z,p,e⟩ := mem_image.mp d
    have f := w.inj (w.stock a U (world_sub (mem_filter.mp p).1)) (w.stock b Z v) e
    subst z
    exact t (mem_image_of_mem _ (mem_filter.mpr ⟨in_world.mpr q,(mem_filter.mp p).2⟩))
  exact fun l => w.later_off (late_late r q) (image_mono _ (filter_subset ..) l)

omit bs w' in
theorem Record.next_shown (f : Filed rank o a (W \ U) id γ v z₀ D₀ n l p₀ q₀)
    (d : Port.base D₁ = Port.base D₀) :
    Shown (slot v id) (color γ) (capacity v) (capacity v)
       (Permit rank o b (W \ Z) (slot v id)) z₀.1.2 z₀.1.1 (Port.base D₁) z₀.2.1 := by
  rw [d]
  exact f.base.narrow (fun _ _ => permit_mono w.first r (sdiff_subset_sdiff (Subset.refl W) u))

end NR15.Root.Board
