import NR15.Current.Bound
import NR53.InitLabPeriodTransferSlots
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Current

open NR53 NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Mouth NR15.Descent NR15.Ridge
open NR15.Root.High.Logbook Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d b k t n₀ r₀ H D : ℕ}
  {i : Fin n} {j : Fin m} {e : Fin m ↪ Fin n}
  {f g u : Replace.Packet F} {p q : Scale} {X : Finset (Fin n)}
  {A : Set (Fin n)} {B : Set (Fin m)} {x y : Cabinet F}


open NR53.Wedge NR53.Wedge.Spin NR53.Branched.Rescan.Period
variable {γ : Fin n → Bool} {γ₁ : Fin m → Bool}
def Dark (p : Scale) (γ : Fin n → Bool) := ∀ i, γ i = true ↔ i.val < p.2.1

theorem formula (a : Dark p γ) (A : Set (Fin n)) :
    mass p A = p.1.1 * #(Bands.rows γ A) + 2*p.1.2 * #A.toFinset := by
  have h : Bands.rows γ A = A.toFinset.filter fun i => i.val < p.2.1 := by
    ext i
    simp [Bands.rows,a i]
  rw [Mouth.measure,h]

theorem cards (a : Set.BijOn e B A) : #B.toFinset = #A.toFinset := by
  apply card_bij (fun i _ => e i)
  · exact fun _ m => Set.mem_toFinset.mpr (a.1 (Set.mem_toFinset.mp m))
  · exact fun _ _ _ _ h => e.injective h
  intro i h
  obtain ⟨j,m,rfl⟩ := a.2.2 (Set.mem_toFinset.mp h)
  exact ⟨j,Set.mem_toFinset.mpr m,rfl⟩

theorem bound (z : Next p q n m) (a : Dark p γ) (b : Dark q γ₁)
    (r : Set.BijOn e B A) (Z : List (Fin n)) (f : Z.Nodup)
    (s : ∀ i ∈ Z, i ∈ A) (w : -2 ≤ Wedge.weight (signs γ) Z)
    (c : ∀ i ∈ B, γ₁ i = switched γ Z (e i)) :
    Cross p q A B := by
  have l := cards r
  have h := Bound.tally_bij r c
  rw [Bound.tally_switch Z f s] at h
  have y := Bound.tally_rows γ A
  have t := Bound.tally_rows γ₁ B
  have d : #(Bands.rows γ₁ B) ≤ #(Bands.rows γ A) + 2 := by omega
  rw [Cross,formula a,formula b,l,z.bases]
  have k := Nat.mul_le_mul_left p.1.1 d
  rw [Nat.mul_add,mul_comm _ 2] at k
  omega

theorem next (z : q.1 = p.1) (v : p.2.2 + 2*p.1.1 ≤ q.2.2)
    (n₁ : m ≤ n) (d₁ : q.2.1 ≤ p.2.1) : Next p q n m := by
  have h : #(univ.filter fun i : Fin m => i.val < q.2.1) ≤
      #(univ.filter fun i : Fin n => i.val < p.2.1) := by
    apply card_le_card_of_injOn (Fin.castLE n₁)
    · intro i e
      exact mem_filter.mpr ⟨by simp,(mem_filter.mp e).2.trans_le d₁⟩
    exact fun _ _ _ _ a => Fin.ext (congrArg (fun i : Fin n => i.val) a)
  refine ⟨z,v,?_⟩
  unfold all
  rw [Mouth.measure,Mouth.measure,z]
  simp only [Set.toFinset_univ]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ h)
  apply Nat.mul_le_mul_left
  simpa using n₁


end NR15.Current
