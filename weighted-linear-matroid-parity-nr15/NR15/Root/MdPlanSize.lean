import NR15.Root.MdExtracted
import NR15.Return.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Rank
open NR53 Wedge Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Ledger
open Wedge.Spin.Deferred.Ledger.Masks Palette NR53.Phys NR53.Repair.Actual
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}
open NR53.Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}
variable {v₀ v₁ : Extension F}
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}
open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}
variable {w₁ d₁ t₁ : ℤ}
open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}


open Phys Reader

variable {b₂ : Folio F} {n₀ : Notice F} {M₀ : ℕ}
  {m₀ N₂ H₂ b₀ q₀ : ℕ} {lit : Mem Bool}

open NR53.Front Phys.Reader.Collect.Balance Postorder.Split.Pages.Compressed
variable {Δ : Set (Fin n)} {x₀ : Upper (Fin n)} {ρ : Fin n → Fin n} {π₁ : Fin n → ℤ}
  {M₁ N₁ : Mem (Pile F)} {r₁ : Mem Bool} {d₁₀ d₂ : Postorder.Split.Table} {md me : Mem ℕ}
  {δ₂ : ℝ}
local notation "emb" => Function.Embedding.refl (Fin n)


variable [NeZero n]

open NR53.Wedge.Spin.Deferred.Nested NR15.Root.Weave Cut
variable {Δ₀ : Finset (Fin n)} {ν : Replace.Packet F} {χ₁ : Fin n → Bool}
  {π₀ : Fin n → ℤ} {A₀ : Form F (Fin n → F)} {χ₂ : Fin n → Bool}
  {u₂ : ℕ} {Γ₀ : V → Upper (Fin n)}


def lights (χ : Fin n → Bool) := Fintype.card {i // χ i = true}

theorem dark_lights (χ : Fin n → Bool) : dark χ Set.univ = lights χ := by
  rw [Needles.rows_eq,lights,Fintype.card_subtype]
  simp [Bands.rows]

theorem light_bound (χ : Fin n → Bool) : lights χ ≤ n := by
  rw [lights,Fintype.card_subtype]
  exact (card_filter_le ..).trans (by simp)

theorem count_lights (r₀ : Mem Bool) :
    #(Bands.rowSet n r₀) = lights (Bands.colors n r₀) := by
  rw [lights,Fintype.card_subtype]
  rfl

theorem size_lights (r₀ : Mem Bool) :
    Compact.Size r₀ n = lights (Bands.colors n r₀) := Pivot.rows _ _

theorem many_groups
    (m : ∀ g, ∃ i ∈ B.area g, χ₁ i = true) :
    Fintype.card V ≤ lights χ₁ := by
  choose f e c using m
  apply Fintype.card_le_of_injective (fun g => (⟨f g,c g⟩ : {i // χ₁ i = true}))
  intro i j h
  have p : f i = f j := congrArg Subtype.val h
  by_contra z
  exact Set.disjoint_left.mp (B.apart _ _ z) (e i) (p ▸ e j)

theorem two_colors (w : ∀ i ∈ Δ₀, lit i.val = true ∨ χ₁ i = true) :
    #Δ₀ ≤ lights (Bands.colors n lit) + lights χ₁ := by
  simp only [lights,Fintype.card_subtype]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i h
  rcases w i h with l|l
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,l⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,l⟩)

variable (qc :
    Colors b₂.notice b₂.orders b₂.lit b₂.cold B D base Γ₀ b₂.upper b₂.tape ν Δ₀
      χ₁ x₀ ρ π₁ π₀ A₀ u₂ χ₂)
  (eq₀ : ∀ i : Fin n, b₂.mask i.val = true ↔ i ∈ Δ₀)
  (dark₀ : ∀ g, ∃ i ∈ B.area g, b₂.lit i.val = true)
include qc

theorem plan_heads : b₂.cut.1 = Fintype.card V := qc.maps.files.names.count

include eq₀ in
theorem plan_active : b₂.active.1 = #Δ₀ := by
  have w : b₂.dim = n := qc.maps.width.symm
  have l : Lists b₂.mask n b₂.active := by rw [Folio.active,w];exact enumerate_spec ..
  exact (l.named (fun i => (eq₀ i).symm) rfl).1

include eq₀ dark₀ in
theorem plan_units :
    b₂.cut.1 ≤ lights (Bands.colors n b₂.lit) ∧
    b₂.active.1 ≤ lights (Bands.colors n b₂.cold) + lights χ₁ ∧
    b₂.cut.1 ≤ n ∧ b₂.active.1 ≤ n := by
  rw [plan_heads qc,plan_active qc eq₀]
  have i := many_groups (B:=B) (χ₁:=Bands.colors n b₂.lit) dark₀
  exact ⟨i,two_colors qc.paint.marked,i.trans (light_bound _),card_finset_fin_le _⟩

structure Modest (n H : ℕ) (χ : Fin n → Bool) : Prop where
  bound : 100*lights χ + 10 ≤ H*H

variable (zu₀ : Modest n H₂ (Bands.colors n b₂.lit))
  (zu₁ : Modest n H₂ (Bands.colors n b₂.cold)) (u₂' : Modest n H₂ χ₁)

include eq₀ dark₀ zu₀ zu₁ u₂'

theorem plan_busy : 2*b₂.cut.1+b₂.active.1 ≤ 16*(H₂*H₂) := by
  obtain ⟨a,b,_⟩ := plan_units qc eq₀ dark₀
  have := zu₀.bound
  have := zu₁.bound
  have := u₂'.bound
  omega

theorem plan_amount (j : Together n N₂ H₂ b₀ M₀ b₂ M₁ N₁) :
    b₂.raw.plan.1 ≤ 64*n ∧ b₂.raw.plan.1 + 1 ≤ H₂*H₂ - lights χ₁ := by
  have a : b₂.high.table.1 ≤ 4*#(Bands.rowSet n b₂.lit)+2+2*0+b₂.cut.1 := count_tier j.upper
  have b : b₂.low.table.1 ≤ 4*#(Bands.rowSet n b₂.cold)+2+2*b₂.cut.1+b₂.active.1 := count_tier j.lower
  have d : b₂.raw.plan.1 ≤ b₂.high.table.1+b₂.low.table.1 := j.route.route.count_le
  obtain ⟨r,s,g,y⟩ := plan_units qc eq₀ dark₀
  rw [count_lights] at a b
  have l := zu₀.bound
  have u := zu₁.bound
  have c := u₂'.bound
  have p := light_bound (Bands.colors n b₂.lit)
  have l := light_bound (Bands.colors n b₂.cold)
  have z := NeZero.pos n
  omega
 
omit qc eq₀ dark₀ zu₀ zu₁ u₂' in
theorem concise (ν : Replace.Packet F) (s : Fin n → Bool) (r : Upper (Fin n))
    (z : ∃ f π p Q A, Upper.Kept (Branched.orderTag n ν).Known true 0 r f π p
      (signs s) (Q : FamilyOut F (Fin n)) A)
    (c : ν.1 = r.nodes) (u : Coat.Short s ν) : ν.1 ≤ 2*(2*n+1) := by
  obtain ⟨_,_,_,_,_,h⟩ := z
  have a := h.taped.span
  rw [zero_add,← c] at a
  exact NR15.Port.joined_count (fun i : Fin ν.1 => Old.area n ν i.val)
    (fun i => s (Old.pin n ν i.val))
    (fun i j l => a.nested i.val j.val (Nat.zero_le _) l j.isLt)
    (fun i j a b => Fin.ext (u _ i.isLt _ j.isLt a b))

end NR15.Root.Rank
