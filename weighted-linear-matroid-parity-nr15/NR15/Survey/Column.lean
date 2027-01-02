import NR15.Survey.Entries

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}


open NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Repair NR15.Ridge
variable {z : Cabinet F} {D : Tableau F} {u : ℕ → ℕ} {scale : Mouth.Scale}
  {L : List (Stroke F n)} {Z : List (Fin n)} {E : Finset ℕ}

variable {B₀ : Deck F n}

theorem edge_price (m : Uniform g cap) (scale : Mouth.Scale)
    (e : E ⊆ parts g (extant g μ cap) i)
    (v : ∀ k ∈ E, count g i k < cap i) :
    ∑ k ∈ E, Volume.creditAt scale (Q k) ≤ Volume.total scale n * 2 := by
  have b := card_cap g _ i (fun _ a => (part (e a)).2.2)
    (fun _ a => part_bound m (e a)) v
  rw [Nat.sub_self,zero_add] at b
  apply le_trans (sum_le_sum (s:=E) (fun k _ => Volume.cap_value scale (Q k)))
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ b

theorem new_price (h : Extracted n f g u) (v : Registry n x f) (w : Level.Sound n x)
    (p : cap i = low (deck n x) i L) (t : Trail B₀ (deck n x) L)
    (c : ∀ i ∈ Z, μ i) (scale : Mouth.Scale)
    (e : E ⊆ parts g (extant g μ cap) i) (b : ∀ k ∈ E, cap i ≤ count g i k) :
    ∑ k ∈ E, Volume.creditAt scale (Q k) ≤ Volume.credits scale Z L i := by
  have q : E.image (place f u i) ⊆ range (Avenue.future (deck n x) L i) := by
    intro l a
    obtain ⟨k,r,rfl⟩ := mem_image.mp a
    exact mem_range.mpr (h.range_bound v (e r) (b _ r) p)
  apply le_trans _ (Volume.present t scale Z i)
  apply le_trans _ (sum_le_sum_of_subset q)
  rw [sum_image (h.positions e)]
  exact le_of_eq (sum_congr rfl (fun _ d => h.score v w (e d) c scale))

theorem new_column (h : Extracted n f g u) (v : Registry n x f) (w : Level.Sound n x)
    (m : Uniform g cap) (p : cap i = low (deck n x) i L) (t : Trail B₀ (deck n x) L)
    (c : ∀ i ∈ Z, μ i) (scale : Mouth.Scale) :
    ∑ k ∈ parts g (extant g μ cap) i, Volume.creditAt scale (Q k) ≤
      Volume.credits scale Z L i + Volume.total scale n * 2 := by
  rw [← sum_filter_add_sum_filter_not _ (fun k => cap i ≤ count g i k)]
  exact Nat.add_le_add (new_price h v w p t c scale (filter_subset _ _) (fun _ a => (mem_filter.mp a).2))
    (edge_price m scale (filter_subset _ _) (fun _ a => lt_of_not_ge (mem_filter.mp a).2))


end NR15.Root.High.Logbook
