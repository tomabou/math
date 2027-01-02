import NR15.Tier.SwGrowth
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


theorem image_le {T : Type} [DecidableEq T] {f : Fin n → T} {g : Fin n → Fin n}
    (a : ∀ i j, g i = g j → f i = f j) (S : Finset (Fin n)) :
    (S.image f).card ≤ (S.image g).card := by
  let r := Function.invFun g
  have v : f = (f ∘ r) ∘ g := by
    funext i
    exact a _ _ (Function.invFun_eq ⟨i,rfl⟩).symm
  rw [v,← image_image];exact card_image_le

def black (c : Fin n → Bool) := univ.filter (fun i => c i = true)
def classes (u : Route F n (Fin n)) (c : Fin n → Bool) (o : ℕ) :=
  ((black c).image (u.owner o)).card
def deposits (d : Fin n → ℤ) (c : Fin n → Bool) := (black c).image d

theorem black_size (n a : ℕ) : (black (rowBits n a)).card ≤ a := by
  rw [← card_image_of_injective _ Fin.val_injective]
  apply le_trans _ (card_range a).le
  exact card_le_card (by
    intro i e
    obtain ⟨j,h,rfl⟩ := mem_image.mp e
    simpa [black,rowBits] using h)

theorem class_le : classes u₁ (rowBits n a) o ≤ a :=
  card_image_le.trans (black_size _ _)

theorem deposits_le (g : Segment u₁ a₁ o b s) :
    (deposits (u₁.delay o b) a₁).card + classes u₁ a₁ (o+b) ≤
      classes u₁ a₁ o + 2 := by
  let stages := u₁.first o b
  let left := (black a₁).filter (fun i => stages i < b)
  let right := (black a₁).filter (fun i => ¬ stages i < b)
  have joined : left ∪ right = black a₁ := filter_union_filter_not_eq _ _
  let r := u₁.owner o
  have same (i j) (l : r i = r j) : stages i = stages j :=
    le_antisymm (g.prior l.symm) (g.prior l)
  have dis : Disjoint (left.image r) (right.image r) := by
    apply disjoint_left.mpr
    intro t u v
    obtain ⟨j,l,rfl⟩ := mem_image.mp u
    obtain ⟨i,m,t⟩ := mem_image.mp v
    exact (mem_filter.mp m).2 ((same _ _ t).symm ▸ (mem_filter.mp l).2)
  have total := card_union_of_disjoint dis
  rw [← image_union,joined] at total
  have prior : (deposits (u₁.delay o b) a₁).card ≤ (left.image r).card + 1 := by
    refine le_trans (card_le_card (t:=insert (u₁.now o b) (left.image (u₁.delay o b))) ?_)
      ((card_insert_le _ _).trans (Nat.add_le_add_right (image_le (fun _ _ => g.same_time) left) 1))
    intro z h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    by_cases p : stages i < b
    · exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨m,p⟩,rfl⟩)
    have y : u₁.first o b i = b := le_antisymm (u₁.first_bound _ _ _) (le_of_not_gt p)
    rw [Route.delay,y];exact mem_insert_self _ _
  have new : classes u₁ a₁ (o+b) ≤ (right.image r).card + 1 := by
    refine le_trans (card_le_card (t:=insert (u₁.owner (o+b) s)
      (right.image (u₁.owner (o+b)))) ?_)
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        (image_le (fun _ _ h => g.together h le_rfl) right) 1))
    intro z h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    by_cases p : stages i < b
    · refine mem_insert.mpr (.inl ((g.class_iff le_rfl).mpr (.inr ⟨p,?_⟩)))
      have v := (g.rows 0 g.positive).held
      rw [g.same 0 g.positive] at v
      exact lt_of_le_of_lt (u₁.first_le g.positive v) g.positive
    exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨m,p⟩,rfl⟩)
  change _ ≤ ((black a₁).image r).card + 2
  omega

end March
end NR15.Radius
