import Rank2.Prime.ExponentDecode

/-! A monomial with the requested row and column names. The returned exponents are
actual coefficient indices, including when one of the input dimensions vanishes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Matrix MvPolynomial Finset

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {s t : Support m} {P Q : Pol m K} {d e : Degree m}
  {I : Fin r ↪ Fin n} {J : Fin r ↪ Fin p} {y : Primal.Report n p m}

def degree (h : Fin m → ℕ) : Degree m := Finsupp.equivFunOnFinite.symm h

@[simp] theorem degree_at (h : Fin m → ℕ) (i : Fin m) : degree h i = h i := by
  simp [degree]

def Exact (a : Data n p m K) (y : Primal.Report n p m) (h : Fin m → ℕ) : Prop :=
  (∀ i, h i ≤ 2 ∧ (h i ≠ 0 ↔ y.2.1 i = true)) ∧
  ∃ (I : Fin y.1 ↪ Fin n) (J : Fin y.1 ↪ Fin p),
    Primal.Names y.2.2.1 I ∧ Primal.Names y.2.2.2 J ∧
    (minor a (Support.all m) I J).coeff (degree h) ≠ 0

theorem extract (hy : Primal.Recorded a y) (ht : Optimal (input a y) t) :
    Exact a y (digit y.2.1 t) := by
  obtain ⟨hr,hs,I,J,hI,hJ,hn⟩ := hy
  obtain ⟨e,he⟩ := exists_coeff (second_nonzero hI hJ hn ht)
  have ⟨hee,he'⟩ := second_exact hI hJ ht he
  have hn' : (border a y.2.1 (Support.all m) I J).det.coeff e ≠ 0 := hee ▸ he
  obtain ⟨d,heq,hc⟩ := (reciprocal ..).reflect hn'
  have hd : (minor a y.2.1 I J).coeff d ≠ 0 := hc ▸ hn'
  have ⟨h₁,h₂⟩ := first_exact hs hr hd
  have hu := identify heq h₂ he'
  refine ⟨?_,I,J,hI,hJ,?_⟩
  · intro i
    cases hi : y.2.1 i <;> cases hj : t i <;> simp [digit,hi,hj]
  · change (minor a (Support.all m) I J).coeff (digits y.2.1 t) ≠ 0
    rwa [← hu]

theorem trivial_size (hy : Primal.Recorded a y) (h : ¬(0 < n ∧ 0 < p)) :
    Exact a y (fun _ => 0) := by
  obtain ⟨hr,hs,I,J,hI,hJ,hn⟩ := hy
  have h1 := Fintype.card_le_of_embedding I
  have h2 := Fintype.card_le_of_embedding J
  rw [Fintype.card_fin,Fintype.card_fin] at h1 h2
  have hzero : Pencil.rank a (Support.all m) = 0 := by omega
  have haz (i : Fin m) : y.2.1 i ≠ true := fun hi =>
    Nat.not_lt_zero _ (hzero ▸ hs.2 i hi)
  obtain ⟨d,hd⟩ := exists_coeff hn
  obtain ⟨h₁,h₂⟩ := first_exact hs hr hd
  refine ⟨fun i => ⟨Nat.zero_le _,iff_of_false (by simp) (haz i)⟩,I,J,hI,hJ,?_⟩
  have hq : d = degree (fun _ : Fin m => 0) := by
    ext i
    rw [degree_at]
    exact not_not.mp (fun he => haz i ((h₂ i).mp (Finsupp.mem_support_iff.mpr he)))
  rwa [← hq]

end Rank2.Exponent

