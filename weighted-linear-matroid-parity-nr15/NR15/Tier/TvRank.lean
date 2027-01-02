import NR15.Tier.TvDates
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
local notation "r₀" => Old.replay τ y H₀
local notation "u₀" => Route.columns r₀ o b
local notation "k₀" => onChildren (Route.owner r₀ (o+b)) (Route.contact r₀ o)

local notation "d₀" => Route.delay r₀ o b
local notation "J₀" => Uncut.change (adjusted s d₀ k₀ u₀) (Route.basis r₀ o)
open Skew.Hubs Phys.Reader.Collect Roll
variable {U H : Type} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}

variable {t : ℤ}
local notation "L₀" => Route.now r₀ o b
local notation "a₀" => Route.price r₀ o s
local notation "D₀" => exiting G s u₀
local notation "P₁" => Route.price r₀ (o+b)
local notation "Δ" => slack y.rows π init

local notation "q₀" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst z))))
local notation "Lx" => Route.zone r₀ o
local notation "old" => Route.owner r₀ o
local notation "P₀₀" => Route.price r₀ o
local notation "K₀" => adjusted s d₀ k₀ u₀
variable {w : Look A z P₀}


namespace March
variable {a₁ : Fin n → Bool} {u₁ : Route F n (Fin n)}
  {d₁ : Fin n → ℤ} {δ : ℤ} {U₁ : Finset (Fin n)}
set_option maxHeartbeats 500000


def bills (D : Finset ℤ) (p l δ : ℤ) :=
  insert l ((insert 0 (insert p D)).biUnion (fun d => Icc d (d+3*δ)))

variable {D₁ : Finset ℤ} {p₁ l₁ : ℤ}

theorem bill_count (D : Finset ℤ) (p l δ : ℤ) :
    (bills D p l δ).card ≤ (D.card+2)*(3*δ.toNat+1)+1 := by
  apply le_trans (card_insert_le _ _)
  refine Nat.add_le_add_right (card_biUnion_le.trans ?_) _
  let T := insert (0:ℤ) (insert p D)
  have q : T.card ≤ D.card + 2 := by
    have v := card_insert_le p D
    have x := card_insert_le 0 (insert p D)
    unfold T;omega
  have m (d : ℤ) : (Icc d (d+3*δ)).card ≤ 3*δ.toNat+1 := by
    rw [Int.card_Icc];omega
  have u := sum_le_sum (s:=T) (fun i _ => m i)
  rw [sum_const,smul_eq_mul] at u
  exact u.trans (Nat.mul_le_mul_right _ q)

theorem has_bill (i : ℤ) (z : i = 0 ∨ i = p₁ ∨ i ∈ D₁)
    (a : i ≤ t) (b : t ≤ i+3*δ) : t ∈ bills D₁ p₁ l₁ δ :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨i,by simpa [mem_insert] using z,mem_Icc.mpr ⟨a,b⟩⟩)

theorem local_sub {p q : ℤ → Prop} [DecidablePred p] [DecidablePred q]
    (e : ∀ i, p i → q i) (D : Finset ℤ) : D.filter p ⊆ D.filter q :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,e _ (mem_filter.mp h).2⟩

def due (D : Finset ℤ) (t : ℤ) :=
  (D.filter (fun i => t ≤ i)).card + (D.filter (fun i => t < i)).card

theorem due_anti (D : Finset ℤ) : Antitone (due D) := by
  intro a b e
  apply Nat.add_le_add
  · exact card_le_card (local_sub (fun i h => e.trans h) _)
  exact card_le_card (local_sub (fun i h => e.trans_lt h) _)

theorem due_now (a : t < l) (h : t ∈ D₁) : due D₁ l < due D₁ t := by
  refine Nat.add_lt_add_of_lt_of_le (card_lt_card ⟨local_sub
    (fun i e => a.le.trans e) _,?_⟩) ?_
  · exact fun e => a.not_ge (mem_filter.mp (e (mem_filter.mpr ⟨h,le_rfl⟩))).2
  exact card_le_card (local_sub (fun i h => a.trans h) _)

theorem due_later (a : t < p₁) (b : p₁ ≤ l) (h : p₁ ∈ D₁) : due D₁ l < due D₁ t := by
  refine Nat.add_lt_add_of_le_of_lt (card_le_card (local_sub
    (fun i e => (a.trans_le b).le.trans e) _)) (card_lt_card ⟨local_sub
      (fun i e => (a.trans_le b).trans e) _,?_⟩)
  exact fun e => b.not_gt (mem_filter.mp (e (mem_filter.mpr ⟨h,a⟩))).2

theorem due_bound (D : Finset ℤ) (t : ℤ) : due D t ≤ D.card*2 := by
  rw [Nat.mul_two]
  exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)

end March
end NR15.Radius
