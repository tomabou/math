import BDEmbed
import BDShift

/-!
# Bounded polynomial degree in the entries of a response

A degree bound is witnessed by a linear functional on words of that
length, with an extra constant letter. This is stable under affine
substitution of matrix entries and under restriction.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank
open MvPolynomial
variable {d h k l n m : ℕ} {F : Type} [Field F]

def Fits (h : ℕ) (g : Block d n F → F) : Prop :=
  ∃ L : Covec d h n F, ∀ M, g M = L (tensor h M)

namespace Fits
variable {f g : Block d n F → F}

lemma coord (p : OI.Slots d h n) : Fits h (fun M : Block d n F => tensor h M p) :=
  ⟨LinearMap.proj p,fun _ => rfl⟩

lemma scalar (h : ℕ) (c : F) : Fits h (fun _ : Block d n F => c) := by
  let p : OI.Slots d h n := fun _ => none
  refine ⟨c • LinearMap.proj p, fun M => ?_⟩
  simp [tensor,p,slot]

lemma entry (i j : Row d n) : Fits 1 (fun M : Block d n F => M i j) := by
  simpa [tensor,slot] using (coord (F := F) (fun _ : Fin 1 => some (i,j)))

lemma add (hf : Fits h f) (hg : Fits h g) : Fits h (fun M => f M + g M) := by
  obtain ⟨L,u⟩ := hf
  obtain ⟨K,v⟩ := hg
  exact ⟨L+K, fun M => by simp only [u,v,LinearMap.add_apply]⟩

lemma scale (c : F) (hf : Fits h f) : Fits h (fun M => c * f M) := by
  obtain ⟨L,u⟩ := hf
  exact ⟨c • L, fun M => by simp only [u,LinearMap.smul_apply,smul_eq_mul]⟩

lemma rscale (hf : Fits h f) (c : F) : Fits h (fun M => f M * c) := by
  simpa only [mul_comm c] using scale c hf

lemma sum {ι : Type} {u : ι → Block d n F → F} (S : Finset ι)
    (H : ∀ i ∈ S, Fits h (u i)) : Fits h (fun M => ∑ i ∈ S, u i M) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (scalar (n := n) (d := d) h (0 : F))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

lemma mul (hf : Fits h f) (hg : Fits k g) : Fits (h+k) (fun M => f M * g M) := by
  classical
  obtain ⟨L,v⟩ := hf
  obtain ⟨K,w⟩ := hg
  have H (M : Block d n F) : f M * g M =
      ∑ p, ∑ q, (L (Pi.single p 1) * K (Pi.single q 1)) *
        tensor (h+k) M (Fin.append p q) := by
    rw [v, w, linear_value L, linear_value K, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    have T : tensor (h+k) M (Fin.append p q) = tensor h M p * tensor k M q := by
      unfold tensor
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left,Fin.append_right]
    rw [T]
    exact mul_mul_mul_comm _ _ _ _
  simp only [H]
  apply sum
  intro p _
  apply sum
  intro q _
  exact scale _ (coord _)

lemma up (hf : Fits h f) (le : h ≤ l) : Fits l f := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  simpa only [mul_one] using hf.mul (scalar t (1 : F))

lemma prod {ι : Type} {u : ι → Block d n F → F} (S : Finset ι)
    (e : ι → ℕ) (H : ∀ i ∈ S, Fits (e i) (u i)) :
    Fits (∑ i ∈ S, e i) (fun M => ∏ i ∈ S, u i M) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (scalar (n := n) (d := d) 0 (1 : F))
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

lemma pow_one (hf : Fits 1 f) (r : ℕ) : Fits r (fun M => f M ^ r) := by
  induction r with
  | zero => simpa using (scalar (n := n) (d := d) 0 (1 : F))
  | succ r ih =>
    simpa only [pow_succ] using ih.mul hf

lemma compose {u : Block d m F → Block d n F} (hf : Fits h f)
    (aff : ∀ i j, Fits 1 (fun M => u M i j)) : Fits h (fun M => f (u M)) := by
  classical
  obtain ⟨L,eq⟩ := hf
  have H (M : Block d m F) : f (u M) =
      ∑ p, L (Pi.single p 1) * tensor h (u M) p := by
    rw [eq,linear_value]
  simp only [H]
  apply sum
  intro p _
  apply scale
  have S (a : OI.Slot d n) : Fits 1 (fun M => slot 1 (u M) a) := by
    rcases a with _|⟨i,j⟩
    · exact scalar _ _
    · exact aff i j
  simpa [tensor] using prod (Finset.univ : Finset (Fin h)) (fun _ => 1)
    (fun i _ => S (p i))

lemma eval {u : Block d m F → Data d n F} (p : Poly d n)
    (aff : ∀ a, Fits 1 (fun M => u M a)) :
    Fits p.totalDegree (fun M => onData (u M) p) := by
  have H (M : Block d m F) : onData (u M) p =
      ∑ b ∈ p.support, Int.castRingHom F (coeff b p) * ∏ i ∈ b.support, (u M i) ^ b i :=
    eval₂_eq _ _ _
  simp only [H]
  apply sum
  intro b hb
  apply scale
  exact (prod b.support b fun i _ => (aff i).pow_one (b i)).up (le_totalDegree hb)

lemma embedded (f : Inc k n) (i j : Row d n) :
    Fits 1 (fun M : Block d k F => embedMat f M i j) := by
  unfold embedMat
  simp only [Matrix.mul_apply]
  apply sum
  intro a _
  apply rscale
  apply sum
  intro b _
  exact scale _ (entry _ _)

lemma sandwich (A B : Block d n F) (i j : Row d n) :
    Fits 1 (fun M : Block d n F => (A * M * B) i j) := by
  simp only [Matrix.mul_apply]
  apply sum
  intro a _
  apply rscale
  apply sum
  intro b _
  exact scale _ (entry _ _)

lemma translate (hf : Fits h f) (D : Data d n F) (z : Point n F) :
    Fits h (fun M => f (translated D z M)) := by
  apply hf.compose
  intro i j
  exact (scalar 1 (resp D z i j)).add (sandwich _ _ _ _)

lemma restrict (hf : Fits h f) (e : Inc k n) :
    Fits h (fun M => f (embedMat e M)) :=
  hf.compose (embedded _)

lemma test (D : Data d n F) (t : Test d) (e : Inc t.arity n) :
    Fits t.poly.totalDegree
      (fun M => onData (pull (flatMat (square D + square D * M * square D)) e) t.poly) := by
  apply eval
  intro a
  exact (scalar 1 _).add (sandwich _ _ _ _)

end Fits
end BoundedRank
