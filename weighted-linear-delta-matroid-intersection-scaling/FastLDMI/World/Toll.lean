import FastLDMI.World.Chart
import FastLDMI.Rebuild.Metric

/-! # Transporting the location inequality through both stages of a move -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Motion
noncomputable section
variable {V R K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {x : Store V K} {L : Matrix V V K}
  {t : Finset V} {p : Decision V K} {u : ℤ}
  {g : V → R} {f : R → R → ℤ} {r : V → ℤ}

def Fares (g : V → R) (f : R → R → ℤ) (q : V → ℤ) (B : Matrix V V K) :=
  ∀ ⦃i j⦄, B i j ≠ 0 → f (g i) (g j) ≤ q i + q j

structure Placed (g : V → R) (f : R → R → ℤ) (x : Bed V K) : Prop where
  fixed : ∀ i, g (x.m i) = g i
  price : Fares g f x.q x.B

namespace Fares
variable {q a : V → ℤ} {B A : Matrix V V K}

omit [Fintype V] [DecidableEq V] in
theorem localize (b : Fares g f q B) (pos : ∀ i j, g i ≠ g j → 0 < f (g i) (g j)) :
    LocalTo g (tight q B) := by
  intro i j n
  have u := lead_weight n
  unfold tight at n
  rw [lead_eq u] at n
  by_contra h
  have := b n
  have := pos i j h
  rw [Pi.neg_apply] at u; omega

omit [DecidableEq V] in
theorem transfer (b : Fares g f q B) {R' : Type} {h : V → R'} {s : R' → R' → ℤ}
    (block : LocalTo g A) (rel : ∀ i j, A i j ≠ 0 → q i ≤ a j + r j)
    (dist : ∀ i j, g i ≠ g j → s (h i) (h j) + r i + r j ≤ f (g i) (g j))
    {i j} (y : g i ≠ g j) (n : (Aᵀ * B * A) i j ≠ 0) :
    s (h i) (h j) ≤ a i + a j := by
  rw [Matrix.mul_apply] at n
  obtain ⟨k,_,n⟩ := exists_ne_zero_of_sum_ne_zero n
  have ⟨p,v⟩ := mul_ne_zero_iff.mp n
  rw [Matrix.mul_apply] at p
  obtain ⟨l,_,p⟩ := exists_ne_zero_of_sum_ne_zero p
  have ⟨z,w⟩ := mul_ne_zero_iff.mp p
  rw [transpose_apply] at z
  have e := b w
  rw [block z,block v] at e
  have := rel _ _ v
  have := rel _ _ z
  have := dist i j y
  omega

end Fares

namespace Pending

theorem inherit_place (b : Pending P x L) (j : Placed g f x.toBed)
    (zero : ∀ i, f (g i) (g i) = 0) : Placed g f (release x).toBed := by
  refine ⟨fun i => (j.fixed _).symm.trans ?_,?_⟩
  · change g (x.m (scatter x i)) = _
    rw [b.same,j.fixed]
  intro i k n
  change reload x i k ≠ 0 at n
  by_cases z : g i = g k
  · have v := b.price_out n
    rw [z,zero]
    change 0 ≤ x.q i + x.q k
    rw [Pi.neg_apply] at v
    omega
  have h : x.m i ≠ x.m k := fun y => z (by rw [← j.fixed i,y,j.fixed])
  rw [reload,of_apply,if_neg h] at n
  refine j.price.transfer (r := fun _ => 0) ?_ (fun _ _ t => ?_) ?_ z n
  · intro l m u
    rw [← j.fixed l,show x.m l = x.m m from b.undo_ok.localBack u,j.fixed]
  · rw [add_zero]; exact b.allowed t
  intro i k _; simp

end Pending
end
end FastLDMI.Arbor
