import Rank2.Index.Classify

/-! A realized two-column reduction. Every output row is made explicitly. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}

variable [Fintype J] {D : Matrix (Fin n) J K} {p : Fin n → K}
    {f : Fin n → Fin n} {a : Fast.Labels d n}

def narrow (hn : n ≤ d) : Code (Both (Point d) (Node n)) (Mat (Fin n) (Fin 2)) :=
  .keep (.tab fun i => atIdx .fst (Fin.castLE hn i))
    (.matrix fun i j =>
      let x := atIdx (.seq (.seq .fst .snd) .fst) i
      let k := atIdx (.seq (.seq .fst .snd) .snd) i
      if j = 0 then x else .mul x (.read .snd k))

theorem narrow_ok (hn : n ≤ d) (hz : Stage.Alphabet g h z) (hp : Stage.Bounded g h p)
    (f : Fin n → Fin n) :
    Cost g (narrow hn) (z,p,f) (duo p f (z ∘ Fin.castLE hn)) (n*22) (h+h+3) := by
  let X := Both (Point d) (Node n)
  let y : X K := (z,p,f)
  let z' := z ∘ Fin.castLE hn
  have hz₀ : Cost g (.fst : Code X (Point d)) y z 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2⟩
  have ht := Cost.table (fun i => hz₀.get (Fin.castLE hn i))
  rw [Fintype.card_fin] at ht
  have hy : Cost g (.fst : Code (Both X (Point n)) X) (y,z') y 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2,hp,fun _ => trivial⟩
  have hv : Cost g (.snd : Code (Both X (Point n)) (Point n)) (y,z') z' 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,fun i => hz.2 _⟩
  unfold narrow
  have hh (i : Fin n) (j : Fin 2) :
      Cost g (if j = 0 then atIdx (.seq (.seq .fst .snd) .fst) i else
        .mul (atIdx (.seq (.seq .fst .snd) .fst) i) (.read .snd (atIdx (.seq (.seq .fst .snd) .snd) i))
        : Code (Both X (Point n)) Scalar) (y,z') (duo p f z' i j) 6 (h+h+3) := by
    simp only [duo,Matrix.of_apply]
    by_cases he : j = 0
    · simp only [he,ite_true]; exact (hy.right.left.get i).weaken (by decide) (by omega)
    · simp only [he,ite_false]
      exact ((hy.right.left.get i).mul (hv.read (hy.right.right.get i))).weaken le_rfl (by omega)
  have hc := ht.keep (Cost.matrix hh)
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  exact hc.weaken (by unfold matCost; omega) (by omega)

def shrink (hn : n ≤ d) (a : Fast.Labels d n) (J : Type) [Fintype J] [Online.Address J] :
    Code (Main d n J) (Mat (Fin n) (Fin 2)) :=
  .seq (.pair .fst (classify a J)) (narrow hn)

theorem shrink_ok [Online.Address J] (hn : n ≤ d) (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (hD : Low g h (Mat (Fin n) J) D) (hh : 2 ≤ h) :
    ∃ E : Matrix (Fin n) (Fin 2) K, Cost g (shrink hn a J) (z,D) E
      (classCost n (Fintype.card J) w+n*22) (bump P n h) ∧ Share D E := by
  have hz₀ : Cost g (.fst : Code (Main d n J) (Point d)) (z,D) z 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hz.2⟩
  obtain ⟨p,f,hp,hf,hg⟩ := classify_ok ha hz hD hh
  exact ⟨_,((hz₀.pair hp).seq (narrow_ok hn hz hg f)).weaken (by omega)
    (by unfold bump; omega),hf.duo (hz.1.comp (Fin.castLE_injective hn))⟩
end Rank2.Keys
