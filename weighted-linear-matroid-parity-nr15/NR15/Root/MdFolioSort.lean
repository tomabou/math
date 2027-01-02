import NR15.Root.MdFolioMerge
import NR15.Flag.MZBlack
import NR15.Flag.MZArrival
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie

open NR53.Wedge.Spin.Deferred.Nested.Returning
variable {x' y' : Grid F} {q₀ : ℕ}
attribute [local instance] nonempty_world

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {k₁ m₂ : ℕ}
  {R₁ : Parent F I₀ n k₁ rel₁} {D₂ : I₀ → Act F n} {book₀ : Binder F}
  {moved : Upper (Fin n)} {leg : Branched.Layout p S n}
  {η : Fin n → ℤ} {echo : Flip.Board F} {z : Part F n}

open NR53.Branched.Reduce
open NR15.Tier.Track
variable {gate gate₀ : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}

variable {r₀ k₂ : ℕ}


open NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Laurel

def FirstOn (s : Fin n → Bool) (u : Set (Fin n)) :=
  ∀ i ∈ u, ∀ j ∈ u, s i = true → s j = false → i < j

theorem front (d : ℕ) (u : Set (Fin n)) : FirstOn (rowBits n d) u := by
  intro i _ j _ hi hj
  have x : i.val < d := of_decide_eq_true hi
  have y : ¬j.val < d := of_decide_eq_false hj
  exact x.trans_le (le_of_not_gt y)

theorem FirstOn.of_frame {u : Set (Fin n)}
    (t : s = rowBits n d₀ ∘ e)
    (v : ∀ i ∈ u, ∀ j ∈ u, e i < e j ↔ i < j) : FirstOn s u := by
  rw [t]
  exact fun i a j b p q => (v i a j b).mp (front d₀ Set.univ _ trivial _ trivial p q)

theorem paint_tint (m₀ : Mem Bool) (r : Bands.colors n m₀ = s) :
    s ∘ ordered n m₀ = rowBits n (lights s) := by
  rw [← r]
  have h : (black n m₀).1 = lights (Bands.colors n m₀) := by
    rw [black_count,lights,Fintype.card_subtype];rfl
  rw [← h]
  exact black_tint n m₀

theorem FirstOn.resorted {u : Set (Fin n)} (v : FirstOn s u)
    (m₀ : Mem Bool) (r : Bands.colors n m₀ = s) :
    ∀ i ∈ u, ∀ j ∈ u, (ordered n m₀).symm i < (ordered n m₀).symm j ↔ i < j := by
  intro i a j b
  by_cases y : s i = s j
  · rw [← r] at y
    exact black_order n m₀ i j y
  have h := paint_tint m₀ r
  have q (i : Fin n) : rowBits n (lights s) ((ordered n m₀).symm i) = s i := by
    rw [← h,Function.comp_apply,Equiv.apply_symm_apply]
  have w := front (n:=n) (lights s) Set.univ
  cases h₁ : s i <;> cases h₂ : s j
  · exact (y (h₁.trans h₂.symm)).elim
  · have d := w _ trivial _ trivial ((q j).trans h₂) ((q i).trans h₁)
    exact iff_of_false (not_lt_of_ge d.le) (not_lt_of_ge (v j b i a h₂ h₁).le)
  · exact iff_of_true (w _ trivial _ trivial ((q i).trans h₁) ((q j).trans h₂)) (v i a j b h₁ h₂)
  exact (y (h₁.trans h₂.symm)).elim

theorem FirstOn.inherited {u v : Set (Fin n)}
    (p : FirstOn s u) (t : v ⊆ u) (y : ∀ i ∈ v, s i = σ i) :
    FirstOn σ v :=
  fun i x j z a b => p i (t x) j (t z) ((y i x).trans a) ((y j z).trans b)

namespace Shown
variable (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
  (cold : Reserve P₀ base stub N H a b M₀ f active flags)
  (hot : Stowed g N H a b M₀)
  (claim : Claim P₀ D base g f mask Δ)
include ans

variable {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ}
  (tr : Tilt.Travel n N H a b m z.shape z.owner z.fees z.bits z.chart D₀ p₀ z.lit)
  (sc : g.Left)
  (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
  (u₀ : Unfolded P₀ D g f z log mask Y W K)
include hot cold tr sc

omit sc in
theorem sorted_on
    (x : FirstOn g.bits g.shape.hiddenᶜ) (y : FirstOn f.bits Set.univ)
    (k : ℕ) (h : k ∈ Matching.chosen n N H a z.chart z.lit (fun i => i ∈ Δ)) :
    FirstOn z.bits (Old.area n z.chart k) := by
  have w := ans.colors
  rcases Colors.located (t:=k) (src:=g.File) (low:=f.File) (dst:=z.File) w h.1 with
      ⟨i,b,rfl,v⟩|⟨l,i,b,rfl,v⟩
  · have r := Colors.open_of_new (src:=g.File) (low:=f.File) (dst:=z.File) w hot.deep tr.tint b h.2
    change Old.area n z.chart _ = Old.area n g.chart i at v
    rw [v]
    exact x.inherited (fun _ p => Set.disjoint_left.mp r.2 p)
      (fun j p => (congrFun hot.tint j).symm.trans
        (Colors.same_dark (src:=g.File) (low:=f.File) (dst:=z.File) w r.2 j p))
  have r := (Colors.below_iff (src:=g.File) (low:=f.File) (dst:=z.File) w tr.tint b).mpr h.2
  change Old.area n z.chart _ = Old.area n f.chart i at v
  rw [v]
  exact y.inherited (Set.subset_univ _)
    (fun j p => (congrFun cold.ready.tray.tint j).symm.trans
      (Colors.clear_bottom (src:=g.File) (low:=f.File) (dst:=z.File) w b r.2 j p))

omit sc in
theorem stable (x : FirstOn g.bits g.shape.hiddenᶜ) (y : FirstOn f.bits Set.univ) :
    ∀ k ∈ Matching.chosen n N H a z.chart z.lit (fun i => i ∈ Δ),
      ∀ i ∈ Old.area n z.chart k, ∀ j ∈ Old.area n z.chart k,
        (ordered n z.lit).symm i < (ordered n z.lit).symm j ↔ i < j :=
  fun k h => (ans.sorted_on cold hot tr x y k h).resorted z.lit tr.tint

end Shown
end NR15.Root.Cargo
