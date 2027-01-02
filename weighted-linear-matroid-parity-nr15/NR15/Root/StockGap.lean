import NR15.Root.StockRecord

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
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}

variable {R₀ G₀ G₁ k₀ k₁ : ℕ} {U₀ U₁ : Finset I}
    {D₁ D₂ : Factors F} {flag : Bool}

variable (r₀ : Record M W U₀ o a rank γ id v y₀)
    (r₁ : Record M W U o b rank γ id v y₁)
    (t₀ : U₀ ⊆ U) (d : Slots.Weak rank a b)
include r₀ r₁ t₀ d

omit r₀ r₁ d in
theorem unit_join : U₀ ∪ (U \ U₀) = U := by
  ext i
  simp only [mem_union,mem_sdiff]
  exact ⟨fun u => u.elim (@t₀ i) And.left,fun p => or_iff_not_imp_left.mpr fun e => ⟨p,e⟩⟩

omit r₀ t₀ d in
theorem Record.fresh : U \ U₀ ⊆ W \ U₀ :=
  sdiff_subset_sdiff r₁.trace.inside (Subset.refl _)

theorem gap_pointed : Pointed (slot v id) (next o a b (U \ U₀)) (via v y₀ y₁) :=
  r₀.via r₀.current (by rw [unit_join t₀]; exact r₁.current) r₁.fresh d

theorem gap_flush :
    Hollow.Flush (remaining M o a U₀) (next o a b (U \ U₀)) (remaining M o b U)
      (stock rank o b (W \ U)) := by
  have h := r₀.trace.regular r₀.first
  have p : Disjoint U₀ (U \ U₀) := disjoint_sdiff_self_right
  have w := (advance (r₀.first.keep d) p h).mpr
    (by rw [unit_join t₀]; exact r₁.trace.regular r₀.first)
  have e := stock_flush (W:=W) r₀.first r₀.alt h d w p
  rwa [unit_join t₀] at e

theorem gap_count :
    (via v y₀ y₁).1 = (changes a b).card * 2 + (y₁.1-y₀.1)*2 := by
  rw [(gap_pointed r₀ r₁ t₀ d).size,next_size,card_sdiff_of_subset t₀,r₀.trace.count,
    r₁.trace.count,Nat.sub_mul]
  omega

theorem gap_width : (via v y₀ y₁).1 ≤ 2*black v := by
  have h := black_size r₀.graded (gap_flush r₀ r₁ t₀ d).elim.regular
  have t := card_le_card (Partition.dark_le (color γ) (in_next (o:=o) d (r₁.fresh (U₀:=U₀))))
  have u := r₀.dark.size
  have l := r₀.limit
  rw [(gap_pointed r₀ r₁ t₀ d).size,← h]
  omega

theorem gap_fits : (via v y₀ y₁).1 ≤ 2*total v+1 :=
  (gap_width r₀ r₁ t₀ d).trans ((Nat.mul_le_mul_left _ r₀.size).trans (Nat.le_succ _))

theorem gap_positive (p : y₀.1 < y₁.1) : 0 < (via v y₀ y₁).1 := by
  rw [gap_count r₀ r₁ t₀ d]
  omega

theorem gap_visible (u : Display M W U₀ o a rank id v D₀) :
    Display M W U o b rank id v (cooked D₀ (via v y₀ y₁) (2*total v+1)).2 := by
  have p := gap_flush r₀ r₁ t₀ d
  have s := stock_mono r₀.first d (sdiff_subset_sdiff (Subset.refl W) t₀)
  exact Visible.build u (r₀.scope.sub (r₀.stock a U₀))
    ((in_next d r₁.fresh).trans world_sub) (gap_pointed r₀ r₁ t₀ d) p.elim s p.prior

end NR15.Root.Board
