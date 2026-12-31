import Rank2.Internal.ValueDeterminant
import Rank2.Prime.ExponentSpeed

/-! Ordering the two sets of named rows and columns removes the sign ambiguity
in a coefficient. Sorting here is used only to state the specification; the
machine corrects its own pivot order by counted comparisons. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Pencil Matrix Exponent

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {t : Support m} {y : Primal.Report n p m}

theorem ordered_names {s : Support n} {I : Fin r ↪ Fin n} (hi : Primal.Names s I) :
    ∃ (J : Fin r ↪ Fin n) (σ : Equiv.Perm (Fin r)), StrictMono J ∧
      Primal.Names s J ∧ ∀ k, J k = I (σ k) := by
  let u := Finset.univ.map I
  have hu : u.card = r := by simp [u]
  let J := (u.orderEmbOfFin hu).toEmbedding
  have he : Set.range J = Set.range I := by
    rw [show Set.range J = (u : Set (Fin n)) from u.range_orderEmbOfFin hu]
    simp [u]
  obtain ⟨σ,hσ⟩ := represented (f := I) (i := J) (fun a => by
    rw [he]
    exact Set.mem_range_self _)
  refine ⟨J,σ,(u.orderEmbOfFin hu).strictMono,?_,hσ⟩
  intro i
  rw [he]
  exact hi i

theorem sorted_names (hy : Primal.Recorded a y) :
    ∃ (I : Fin y.1 ↪ Fin n) (J : Fin y.1 ↪ Fin p), StrictMono I ∧ StrictMono J ∧
      Primal.Names y.2.2.1 I ∧ Primal.Names y.2.2.2 J ∧ minor a y.2.1 I J ≠ 0 := by
  obtain ⟨_,_,i,j,hi,hj,hd⟩ := hy
  obtain ⟨I,σ,hm,hI,hσ⟩ := ordered_names hi
  obtain ⟨J,τ,hn,hJ,hτ⟩ := ordered_names hj
  refine ⟨I,J,hm,hn,hI,hJ,?_⟩
  unfold minor at hd ⊢
  rw [pair_det _ i j hσ hτ]
  rcases Int.units_eq_one_or σ.sign with h₁ | h₁ <;>
    rcases Int.units_eq_one_or τ.sign with h₂ | h₂ <;> simp [h₁,h₂,hd]

def pick (m : ℕ) (I : Fin r ↪ Fin n) : Fin (side r m) ↪ Fin (side n m) :=
  (number r m).symm.toEmbedding.trans (select m I)

@[simp] theorem pick_at (I : Fin r ↪ Fin n) (x : Axis r m) :
    pick m I (number r m x) = select m I x := by simp [pick]

theorem range_pick (I : Fin r ↪ Fin n) :
    Set.range (pick m I) = Set.range (select m I) := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨(number r m).symm b,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨_,pick_at I b⟩

theorem pick_mono {I : Fin r ↪ Fin n} (hi : StrictMono I) : StrictMono (pick m I) := by
  intro a b
  obtain ⟨x,rfl⟩ := (number r m).surjective a
  obtain ⟨z,rfl⟩ := (number r m).surjective b
  rw [pick_at,pick_at]
  rcases x with x | x <;> rcases z with z | z
  · simp [number,Fin.lt_def,-Fin.val_fin_lt]
  · have ht := (finProdFinEquiv x).isLt
    simp [number,Fin.lt_def,-Fin.val_fin_lt]
    omega
  · have ht := (finProdFinEquiv z).isLt
    simp [number,Fin.lt_def,-Fin.val_fin_lt]
    omega
  · simp [number,Fin.lt_def,-Fin.val_fin_lt]
    exact fun h => hi h

def Certified (a : Data n p m K) (y : Primal.Report n p m) (d : Fin m → ℕ) (c : K) : Prop :=
  Exact a y d ∧ c ≠ 0 ∧
    ∃ (I : Fin y.1 ↪ Fin n) (J : Fin y.1 ↪ Fin p), StrictMono I ∧ StrictMono J ∧
      Primal.Names y.2.2.1 I ∧ Primal.Names y.2.2.2 J ∧
      c = (minor a (Support.all m) I J).coeff (degree d)

theorem degenerate (hy : Primal.Recorded a y) (hz : ¬(0 < n ∧ 0 < p)) :
    Certified a y (fun _ => 0) 1 := by
  obtain ⟨I,J,hm,hn,hI,hJ,_⟩ := sorted_names hy
  refine ⟨trivial_size hy hz,one_ne_zero,_,_,hm,hn,hI,hJ,?_⟩
  have hi := Fintype.card_le_of_embedding I
  have hj := Fintype.card_le_of_embedding J
  simp at hi hj
  have h₀ : y.1 = 0 := by omega
  have : IsEmpty (Fin y.1) := by rw [h₀]; infer_instance
  have hd : degree (fun _ : Fin m => 0) = 0 := by ext; simp
  simp [minor,hd]

end Rank2.Value
