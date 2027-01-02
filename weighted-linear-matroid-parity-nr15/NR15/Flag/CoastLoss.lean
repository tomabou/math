import NR15.Flag.CoastHeads
import NR15.Flag.CoastDebt
/-! The unmarked part of a retired path, excluding its first
slot, is paid by the physical losses. No vertex is charged twice. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

def claims (p : Level.Sound n x) (u : Log) (Z : Set (Fin n)) (q : Slot x) :=
  (cone p q).filter fun r => ¬keeps u (point p r) ∧ Disjoint (Body p r : Set (Fin n)) Z
def waste (N R : ℕ) (p : Level.Sound n x) (u : Log) (Z : Set (Fin n)) (q : Slot x) :=
  #(claims p u Z q)*load N R p q

theorem paid_once (a : root p q) (b : root p r) (l : under p q s) (m : under p r s) :
    q = r := by
  have v := home p s
  have t := l.2.1.trans m.2.1.symm
  exact (branches (m.2.2 v) (l.2.2 v) a t.symm).antisymm
    (branches (l.2.2 v) (m.2.2 v) b t)

theorem total_waste (N R : ℕ) (p : Level.Sound n x) (u : Log) (Z : Set (Fin n))
    (j : Ordered.Growing n x 0) :
    ∑ q ∈ roots p, waste N R p u Z q ≤ losses N R x u Z := by
  let W := claims p u Z
  let s := (roots p).biUnion W
  let L := fun a => scaled N R x (point p a)
  have d : Set.PairwiseDisjoint (↑(roots p)) W := by
    intro q h r k w
    exact disjoint_left.mpr fun a f g => w (paid_once (root_iff.mp h) (root_iff.mp k)
      (mem_cone.mp (mem_filter.mp f).1) (mem_cone.mp (mem_filter.mp g).1))
  refine le_trans (b:=∑ r ∈ s, L r) ?_ ?_
  · unfold s
    rw [sum_biUnion d]
    apply sum_le_sum
    intro q w
    change #(W q) * load N R p q ≤ _
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum (fun r m => ?_)
    rw [(mem_cone.mp (mem_filter.mp m).1).load_eq]
    exact low_charge ..
  change (∑ r ∈ s, scaled N R x (point p r)) ≤ _
  rw [← sum_image (f:=scaled N R x) (pointed p).injOn]
  apply sum_le_sum_of_subset
  intro a t
  obtain ⟨r,k,rfl⟩ := mem_image.mp t
  obtain ⟨q,h,m⟩ := mem_biUnion.mp k
  exact mem_filter.mpr ⟨present j p r,(mem_filter.mp m).2.1,⟨r,rfl,rfl⟩,(mem_filter.mp m).2.2⟩

variable {L : Type} {B : Finset L} {ν : L → Fin n}

def share (p : Level.Sound n x) (ν : L → Fin n) (B : Finset L) (q : Slot x) :=
  B.filter fun l => ν l ∈ Body p q

theorem total_share (p : Level.Sound n x) (ν : L → Fin n) (B : Finset L) :
    ∑ q ∈ roots p, #(share p ν B q) ≤ (2*logFactor n+1)*#B := by
  apply enough
  intro k
  have d : Set.PairwiseDisjoint (↑(layer p k)) (share p ν B) := by
    intro q l r g w
    exact disjoint_left.mpr (fun _ y z => w
      (separate p k l g (mem_filter.mp y).2 (mem_filter.mp z).2))
  rw [← card_biUnion d]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

end NR15.Flag.Aux.Ridge

