import NR53.BundlePrice
import NR53.MoreCost
import NR53.Ties

/-! Cost of a selected real support relative to a current basis.
Prices at this interface have been doubled. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {a : Roster}
open Wedge
variable {e₀ : ℕ} {L : Prices r e₀} {w : Fin p → ℤ} {Q : Finset (Name p S)}

def charge (J : Selection p) (S : Selection r) (w : Fin p → ℤ) (L : Prices r e₀) :
    Name p S → ℤ :=
  Sum.elim (fun i => if i ∈ J then -(2*w i) else 2*w i) (fun i => -(2*L.price i.val))

theorem cost_ite {n : ℕ} (v : Fin n → ℤ) (B : Selection n) :
    cost v B = ∑ i, if i ∈ B then v i else 0 := by
  rw [← sum_filter]; simp [cost]

theorem Describes.real_sum (h : Describes J K S T Q) :
    (∑ i : Fin p, if Sum.inl i ∈ Q then charge J S w L (Sum.inl i) else 0) =
      2*(cost w K - cost w J) := by
  rw [cost_ite,cost_ite,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases m : i ∈ J <;> by_cases n : i ∈ K <;>
    simp [charge,h.real,m,n]

theorem Describes.unit_sum (h : Describes J K S T Q) :
    (∑ i : ↥S, if Sum.inr i ∈ Q then charge J S w L (Sum.inr i) else 0) =
      -(2*cost L.price (S \ T)) := by
  let f := fun i : Fin r => if i ∈ S \ T then -(2*L.price i) else 0
  have m : (∑ i : ↥S, if Sum.inr i ∈ Q then charge J S w L (Sum.inr i) else 0)
      = ∑ i ∈ S, f i := by
    have v : (∑ i : ↥S, f i.val) = ∑ i ∈ S, f i :=
      (sum_subtype S (fun _ => Iff.rfl) f).symm
    rw [← v]
    simp only [h.unit,charge,Sum.elim_inr,f]
  have z : S.filter (fun i => i ∈ S \ T) = S \ T := by ext; simp
  rw [m]
  unfold f cost
  rw [← sum_filter,z,sum_neg_distrib,mul_sum]

theorem Describes.total_charge (h : Describes J K S T Q) (w : Fin p → ℤ) (L : Prices r e₀) :
    ∑ i ∈ Q, charge J S w L i = 2*slack w L J S K T := by
  have m : (∑ i ∈ Q, charge J S w L i) =
      ∑ i, if i ∈ Q then charge J S w L i else 0 := by rw [← sum_filter]; simp
  rw [m,Fintype.sum_sum_type,h.real_sum,h.unit_sum,slack_formula h.fewer]
  ring

end NR53.Ordinary
