import NR15.Flag.CoastMass
/-! Heads are pairwise disjoint at each rank. All marks on a path
are charged to real labels in its highest cell. -/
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

def roots (p : Level.Sound n x) := univ.filter (root p)
def layer (p : Level.Sound n x) (k : ℕ) := (roots p).filter fun q => rank p q = k
@[simp] theorem root_iff : q ∈ roots p ↔ root p q := by simp [roots]

theorem enough (p : Level.Sound n x) (cost : Slot x → ℕ) (h : ∀ k, ∑ q ∈ layer p k, cost q ≤ N) :
    ∑ q ∈ roots p, cost q ≤ (2*logFactor n+1)*N := by
  have t := sum_fiberwise_eq_sum_filter (roots p) (range (2*logFactor n+1)) (rank p) cost
  rw [filter_eq_self.mpr (fun q _ => mem_range.mpr (Nat.lt_succ_of_le (cap p q)))] at t
  rw [← t]
  exact (sum_le_sum (fun k _ => h k)).trans (by simp)

theorem separate (p : Level.Sound n x) (k : ℕ) (l : q ∈ layer p k) (t : r ∈ layer p k)
    (v : i ∈ Body p q) (w : i ∈ Body p r) : q = r := by
  obtain ⟨a,e⟩ := mem_filter.mp l
  obtain ⟨b,m⟩ := mem_filter.mp t
  exact (branches w v (root_iff.mp a) (m.trans e.symm)).antisymm
    (branches v w (root_iff.mp b) (e.trans m.symm))

theorem total_width (p : Level.Sound n x) (k : ℕ) :
    ∑ q ∈ layer p k, #(Body p q) ≤ n := by
  have t : Set.PairwiseDisjoint (↑(layer p k)) (Body p) :=
    fun _ i _ j b => disjoint_left.mpr (fun _ h t => b (separate p k i j h t))
  rw [← card_biUnion t]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem total_black (p : Level.Sound n x) (k : ℕ) :
    ∑ q ∈ layer p k, dark p q ≤ Level.count x := by
  let E q := NR15.Tier.Fold.black x (Body p q)
  have t : Set.PairwiseDisjoint (↑(layer p k)) E := by
    intro q l r g w
    exact disjoint_left.mpr (fun _ y z => w
      (separate p k l g (mem_filter.mp y).1 (mem_filter.mp z).1))
  let s := (layer p k).biUnion E
  have e : ∑ q ∈ layer p k, dark p q = #s := (card_biUnion t).symm
  rw [e]
  have f (i : ↥s) : i.val.val < Level.count x := by
    obtain ⟨a,_,b⟩ := mem_biUnion.mp i.property
    exact (mem_filter.mp b).2
  let g : ↥s → Fin (Level.count x) := fun i => ⟨_,f i⟩
  have l : Function.Injective g := fun i j h =>
    Subtype.ext (Fin.ext (show (g i).val = (g j).val from congrArg Fin.val h))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective g l

theorem total_load (p : Level.Sound n x) (u : n ≤ N) (v : Level.count x ≤ R) :
    ∑ q ∈ roots p, load N R p q ≤ (2*logFactor n+1)*(3*N*R) := by
  apply enough
  intro k
  apply le_trans (sum_le_sum (g:=fun q => N * dark p q + 2*R * #(Body p q)) (s:=layer p k)
    (fun q _ => low_charge ..))
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (Nat.add_le_add (Nat.mul_le_mul_left N ((total_black p k).trans v))
    (Nat.mul_le_mul_left (2*R) ((total_width p k).trans u))).trans (by ring_nf;omega)

end NR15.Flag.Aux.Ridge

