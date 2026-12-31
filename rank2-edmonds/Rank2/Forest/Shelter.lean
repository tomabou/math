import Rank2.Forest.Bisect

/-!
# Conditions preserved at a bisection
The right list additionally records one scalar discrepancy with the
original left endpoint, using frozen entries. Each list has length
linear in the support and number of obligations together.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component Palette

variable {m : ℕ} {I J K T U : Type} [Fintype I] [Online.Address I] [Field K]
    {P : Palette m J T K} {Q : Palette m J U K} {c : J} {N : Node m I}
    {a : Fin m → Fin 2} {f : I → Which}

def shelter (N : Node m I) (c : J) (a : Fin m → Fin 2) : List (Test (Key m J T)) :=
  air N.area c a ++ (Online.ordered Finset.univ).flatMap fun i => tie (N.edge i).tree c a

def secure (N : Node m I) (c : J) (a : Fin m → Fin 2) (f : I → Which) :
    List (Test (Key m J (Value m))) :=
  shelter N c a ++ (Online.ordered Finset.univ).flatMap fun i => [.single (compare c (N.edge i) (f i))]

theorem shelter_size (N : Node m I) (c : J) (a : Fin m → Fin 2) :
    weight (shelter (T := T) N c a) ≤ 242*N.mass := by
  rw [shelter,weight_append]
  have he (i : I) : weight (tie (T := T) (N.edge i).tree c a) ≤ 468 :=
    tie_weight.trans (Nat.mul_le_mul_left _ (pair_count ..))
  have hs := weight_bind (l := (Online.ordered Finset.univ))
    (f := fun i => tie (T := T) (N.edge i).tree c a) (fun i _ => he i)
  rw [Online.length_ordered,Finset.card_univ] at hs
  have ha := air_weight (B := N.area) (c := c) (T := T) (z := a)
  have hm := N.width
  unfold Node.mass at *
  omega

theorem secure_size (N : Node m I) (c : J) (a : Fin m → Fin 2) (f : I → Which) :
    weight (secure N c a f) ≤ 1024*N.mass := by
  rw [secure,weight_append]
  have he (i : I) : weight [Test.single (compare c (N.edge i) (f i))] ≤ 653 := by
    simp only [weight_cons,weight_nil,Test.weight_single]
    have := compare_weight c (N.edge i) (f i)
    omega
  have hs := weight_bind (l := (Online.ordered Finset.univ))
    (f := fun i => [Test.single (compare c (N.edge i) (f i))]) (fun i _ => he i)
  rw [Online.length_ordered,Finset.card_univ] at hs
  have ha := shelter_size (T := Value m) N c a
  unfold Node.mass at *
  omega

theorem shelter_iff : Clear P.read (shelter N c a) ↔
    (∀ i, N.area i = true → P.R (i,a i) c ≠ 0) ∧
      ∀ i, (N.edge i).tree.Oriented P.C (probe P c) := by
  simp only [shelter,clear_append,air_iff,clear_bind,Online.mem_ordered,Finset.mem_univ,
    true_imp_iff,tie_iff]
  exact ⟨fun h => ⟨h.1,fun i => (h.2 i).2⟩,
    fun h => ⟨h.1,fun i => ⟨fun j hj => h.1 j (N.inc i j hj),h.2 i⟩⟩⟩

theorem StableAt.clear (h : StableAt N c P)
    (ha : ∀ i, N.area i = true → a i = pivotIndex (probe P c) i) :
    Clear P.read (shelter N c a) :=
  shelter_iff.mpr ⟨air_iff.mp (air_clear h.live ha),h.oriented⟩

theorem sheltered (h : Clear P.read (shelter N c a)) : StableAt N c P := by
  obtain ⟨hl,ho⟩ := shelter_iff.mp h
  exact ⟨air_live (air_iff.mpr hl),ho⟩

theorem secure_iff :
    Clear (against c P Q).read (secure N c a f) ↔
      Clear Q.read (shelter N c a) ∧ ∀ i, proof c P Q (N.edge i,f i) := by
  rw [secure,clear_append,shelter_iff,shelter_iff]
  simp only [clear_bind,Online.mem_ordered,Finset.mem_univ,true_imp_iff,clear_cons,
    Test.value_single,clear_nil,and_true]
  rfl

theorem secured (hp : StableAt N c P)
    (h : Clear (against c P Q).read (secure N c a f)) :
    StableAt N c Q ∧ ∀ i, Distinct c (N.edge i) P Q := by
  obtain ⟨hs,hf⟩ := secure_iff.mp h
  have hh := sheltered hs
  exact ⟨hh,fun i => (compare_iff (hp.safe i) (hh.safe i)).mpr ⟨f i,hf i⟩⟩

end Rank2.Forest.Secant
