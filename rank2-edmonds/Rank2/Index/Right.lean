import Rank2.OnlineLocal.Index
import Rank2.Index.Duo
import Rank2.Internal.Product

/-! Row reindexing and substitution for the right-hand side of a
restricted transfer. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}

variable [Fintype I] [Fintype J] {D : Matrix I J K} {a : Fast.Labels d n}

theorem slice {U V : Type} [Fintype U] [Fintype V] (hD : Low g h (Mat I J) D)
    (f : U → I) (l : V → J) :
    Cost g (getRows f l) D (D.submatrix f l) (matCost (Fintype.card U) (Fintype.card V) 4) h := by
  have ht := Cost.arg hD
  exact Cost.matrix fun i j => ht.cell (f i) (l j)

def replace (e : I ≃ Fin n) (hn : n ≤ d) (a : Fast.Labels d n) (J : Type) [Fintype J] [Online.Address J] :
    Code (Both (Point d) (Mat I J)) (Mat I (Fin 2)) :=
  .seq (.pair .fst (.seq .snd (getRows e.symm id)))
    (.seq (shrink hn a J) (getRows e id))

def pay (n k w : ℕ) := matCost n k 4 + (classCost n k w+n*22+matCost n 2 4)

theorem replace_ok [Online.Address J] (e : I ≃ Fin n) (hn : n ≤ d) (ha : Fast.LabelsOK a w P)
    (hz : Stage.Alphabet g h z) (hD : Low g h (Mat I J) D) (hh : 2 ≤ h) :
    ∃ E : Matrix I (Fin 2) K, Cost g (replace e hn a J) (z,D) E
      (pay n (Fintype.card J) w) (bump P n h) ∧ Share D E := by
  have hz' := Cost.fst (B:=Point d) (D:=Mat I J) (g:=g) (h:=h) (y:=z) hz.2 D
  have hD' := Cost.snd (A:=Point d) (B:=Mat I J) (g:=g) (h:=h) (y:=D) z hD
  have ht := slice (D:=D) hD e.symm id
  obtain ⟨E,he,hc⟩ := shrink_ok (D:=D.submatrix e.symm id) hn ha hz ht.low hh
  have hv := slice (D:=E) he.low e id
  rw [Fintype.card_fin] at ht
  rw [Fintype.card_fin, show Fintype.card I = n by simpa using Fintype.card_congr e] at hv
  refine ⟨_,((hz'.pair (hD'.seq ht)).seq (he.seq hv)).weaken (by unfold pay; omega)
    (by unfold bump; omega),?_⟩
  intro i j c
  simpa using hc (e i) (e j) c

def compress (hn : 2*m ≤ d) (a : Fast.Labels d (2*m)) (J : Type) [Fintype J] [Online.Address J] :=
  replace (OnlineLocal.number m) hn a J

theorem compress_ok [Online.Address J] {R : Matrix (Line m) J K} {a : Fast.Labels d (2*m)}
    (hn : 2*m ≤ d) (ha : Fast.LabelsOK a w P) (hz : Stage.Alphabet g h z)
    (hR : Low g h (Mat (Line m) J) R) (hh : 2 ≤ h) :
    ∃ E : Matrix (Line m) (Fin 2) K, Cost g (compress hn a J) (z,R) E
      (pay (2*m) (Fintype.card J) w) (bump P (2*m) h) ∧
      ∀ (B : Internal.Mid m K) (S : Area m) (v : Line m → K), Clip B R S v ↔ Clip B E S v := by
  obtain ⟨E,he,hc⟩ := replace_ok (D:=R)
    (OnlineLocal.number m) hn ha hz hR hh
  exact ⟨E,he,fun _ _ _ => hc.clip⟩
end Rank2.Keys
