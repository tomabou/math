import NR15.Root.StockPermit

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

theorem Record.room' : Scope (slot v id) (Board.stock rank o a (W \ U)) (capacity v) :=
  fun _ d => w.scope _ (w.stock a U d)

theorem Record.permitted {D₀ : Port.Factors F} (v₀ : Display M W U o a rank id v D₀)
    (x₀ : Port.width D₀ = 0)
    (d : ∀ i < capacity v, ∀ j, capacity v ≤ j → Port.base D₀ i j = 0) :
    Admissible rank o a (W \ U) id γ v y₀ D₀ := by
  refine ⟨⟨_,w.dark.2⟩,fun _ _ t _ e => w.room' _ (t.1 e),d,?_⟩
  rintro _ S ⟨s,x,h,rfl,e⟩ c y m z
  rw [w.dark.2.1] at c
  have a₀ := v₀ _ h _ (s m)
  rw [Port.access,dot,x₀] at a₀
  simp at a₀
  rw [a₀]
  rcases in_stock.mp h with u|u
  · exact dark_cover w.graded _ _ h _ (s m)
      (fun p => c (mem_image_of_mem _ (mem_filter.mpr ⟨in_world.mpr u,(mem_filter.mp p).2⟩)))
      (fun p => Bool.false_ne_true (z.symm.trans (mem_filter.mp p).2))
  obtain ⟨b,i,rfl,g⟩ := later_plug u
  rw [(later_socket g).row,ite_eq_right (fun r : y = tip I b i => e b i rfl (r ▸ m))]

theorem Record.far (z : Clear A ((world rank o a (W \ U)).image (slot v id))) :
    ∀ i < capacity v, ∀ j, capacity v ≤ j → Vault.patch (total v) A i j = 0 := by
  intro i d j t
  have r : Vault.mirror (total v) i < capacity v := by
    unfold capacity at *
    unfold Vault.mirror; split <;> omega
  rw [patch_at d,ite_eq_right (by omega)]
  refine z _ _ (.inr ?_)
  intro h
  obtain ⟨x,b,rfl⟩ := mem_image.mp h
  exact (w.room' _ (world_sub b)).not_ge t

theorem Record.rebuilt (p : Display M W U o a rank id v D₀) :
    Admissible rank o a (W \ U) id γ v y₀ (clearGrid v D₀ y₀) :=
  w.permitted (w.clear p) rfl (w.far (release_clear w.dark w.active (filter_subset ..)))

omit w in
theorem Setup.new (t : Setup M W o rank γ id v) :
    Admissible rank o o (W \ ∅) id γ v Phase.blank (startGrid v) := by
  have r := (Phase.initial 0 0 t).cur.toRecord
  refine r.permitted t.start_visible rfl (r.far ?_)
  rw [sdiff_empty]
  exact unfold_clear t.blacks.2 t.initial.2 (filter_subset ..)

end NR15.Root.Board
