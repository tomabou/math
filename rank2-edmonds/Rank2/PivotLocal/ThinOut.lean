import Rank2.Online.Ordinal
import Rank2.PivotLocal.Panel
import Rank2.PivotLocal.Bits

/-! A charged scan selects at most one panel of spanning columns, including the zero-rank case. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {m n p d s N w H G v t r b h k : ℕ}
  {I J A B E F K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]
  [DecidableEq E] [DecidableEq F] {g : Gauge K}

namespace ThinOut
open Flow
variable [Online.Address I] [Online.Address E]
variable {U : Matrix E I K} {S : Finset I}

def select (k : Scheme n w H G) (S : Finset I) : Flow (Mat E I) (Mat E I) (Finset I) :=
  (nonzeroRows.withData
    (k.pinv (Code.getRows id ((↑) : S → I))) (fun _ => .fst)).bind original

omit [DecidableEq E] in
theorem select_ok (k : Scheme n w H G) (hu : Small g b U)
    (he : Fintype.card E ≤ n) (hs : S.card ≤ n) :
    ∃ T : Finset I, T.card ≤ Fintype.card E ∧ space U T = space U S ∧
      Holds (select k S) (height g) U U T (3*w+Fintype.card I*10) (roof n H G b 2) := by
  have ht := (Fintype.card_coe S).le.trans hs
  have hA : k.Done g b U (Code.getRows id ((↑) : S → I)) (pick U S) 1 :=
    ⟨(Code.getRows_meets g U id ((↑) : S → I) k.pos he ht).weaken
      (by rw [one_mul]; exact k.area) (Nat.zero_le _),
      (hu.submatrix _ _).mono (roof_mono n H G b (Nat.zero_le 1))⟩
  obtain ⟨r,Q,hq,hQ⟩ := hA.pivot he ht
  have h := nonzeroRows_ok k g Q ht he
  have hr : Meets ((Code.fst : Code (Both (Mat E I) (Mat S E)) _).run (height g)
      (U,Q)) U 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh := (h.withData (g := fun _ => .fst) hq.expr.1 hr).bind (f := original)
    (original_ok (height g) (W := Mat E I) U (pinSet Q))
  exact ⟨_,(chosen hQ).1,(chosen hQ).2,hh.weaken (by omega)
    (max_le (max_le (max_le le_rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _))⟩

def extend (k : Scheme n w H G) (S T : Finset I) :
    Flow (Mat E I) (Mat E I) (Finset I) :=
  (combine S T).bind (select k)

omit [DecidableEq E] in
theorem extend_ok (k : Scheme n w H G) (hu : Small g b U)
    (he : Fintype.card E ≤ n) (S T : Finset I) (hs : S.card + T.card ≤ n) :
    ∃ D : Finset I, D.card ≤ Fintype.card E ∧ space U D = space U S ⊔ space U T ∧
      Holds (extend k S T) (height g) U U D
        (Fintype.card I*23+3*w) (roof n H G b 2) := by
  have hx := combine_ok (height g) (W := Mat E I) U S T
  obtain ⟨D,hD,he',h₂⟩ := select_ok k hu he ((card_union_le ..).trans hs)
  rw [space_union] at he'
  exact ⟨D,hD,he',(hx.bind (f := select k) h₂).weaken (by omega) (Nat.zero_max _).le⟩

def sweep (k : Scheme n w H G) (f : I ↪ Fin s × Fin s) :
    List (Fin s) → Flow (Mat E I) (Mat E I) (Finset I)
  | [] => .ret ∅
  | i::l => (sweep k f l).bind fun T => extend k T (cell f i)

omit [DecidableEq E] in
theorem sweep_ok (k : Scheme n w H G) (hu : Small g b U)
    (he : Fintype.card E ≤ s) (hn : s+s ≤ n) (f : I ↪ Fin s × Fin s)
    (l : List (Fin s)) :
    ∃ T : Finset I, T.card ≤ s ∧ space U T = space U (cells f l) ∧
      Holds (sweep k f l) (height g) U U T
        (l.length*(Fintype.card I*23+3*w)) (roof n H G b 2) := by
  induction l with
  | nil =>
    exact ⟨∅,by simp,rfl,(ret_spec ..).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
  | cons i l ih =>
    obtain ⟨T,hT,ht,h₁⟩ := ih
    obtain ⟨D,hD,hd,h₂⟩ := extend_ok k hu (by omega) T (cell f i)
      ((Nat.add_le_add hT (cell_card f i)).trans hn)
    rw [ht,← space_union] at hd
    rw [sweep,List.length_cons,Nat.succ_mul]
    exact ⟨D,hD.trans he,hd,(h₁.bind (f := fun T => extend k T (cell f i)) h₂).weaken
      le_rfl (max_le le_rfl le_rfl)⟩

def fit (s : ℕ) (I : Type) [Fintype I] [Online.Numbered I] (hi : Fintype.card I ≤ s*s) : I ↪ Fin s × Fin s :=
  let f : Fin (Fintype.card I) ↪ Fin (s*s) :=
    ⟨fun i => ⟨i.val,i.isLt.trans_le hi⟩,
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (s*s) → ℕ) h)⟩
  (Online.Numbered.ordinal I).toEmbedding.trans (f.trans finProdFinEquiv.symm.toEmbedding)


variable [Online.Numbered I]

def all (k : Scheme n w H G) (s : ℕ) (hi : Fintype.card I ≤ s*s) :
    Flow (Mat E I) (Mat E I) (Finset I) :=
  sweep k (fit s I hi) (List.finRange s)

omit [DecidableEq E] in
theorem all_ok (k : Scheme n w H G) (hu : Small g b U)
    (he : Fintype.card E ≤ s) (hn : s+s ≤ n) (hi : Fintype.card I ≤ s*s)
    (hs : 1 ≤ s) :
    ∃ T : Finset I, T.card ≤ s ∧ space U T = U.mulVecLin.range ∧
      Holds (all k s hi) (height g) U U T (s*(s^3*23+3*w)) (roof n H G b 2) := by
  obtain ⟨T,hT,ht,h⟩ := sweep_ok k hu he hn (fit s I hi) (List.finRange s)
  have he' : space U T = U.mulVecLin.range := by
    rw [ht,cells_cover,space,coe_univ,Set.image_univ,← range_mulVecLin]
  rw [List.length_finRange] at h
  have hm : Fintype.card I ≤ s^3 :=
    hi.trans ((pow_two _).ge.trans (Nat.pow_le_pow_right hs (by decide)))
  exact ⟨T,hT,he',h.weaken (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ hm) _)) le_rfl⟩

end ThinOut
end Rank2.PivotLocal
