import NR53.Compress
import NR53.PairIds

/-! The doubled matrix as a materialized dense array, including connector
legs. Its paired-column rank condition is precisely the one in W.1. -/
set_option autoImplicit false
namespace NR53
open Matrix Finset
variable {F : Type} [Field F] {r p : ℕ}

def twinCell (r p : ℕ) (X : Grid F) (i j : ℕ) : F :=
  if j < 2*p then
    if i < r then X i j else 0
  else if j < 4*p then
    if i < r then 0 else X (i-r) (j-2*p)
  else if i < r then
    if j = 4*p+2*i then 1 else 0
  else
    if j = 4*p+2*(i-r)+1 then 1 else 0

def twins (r p : ℕ) (X : Grid F) :=
  rectangle (r+r) (2*(p+p+r)) (twinCell r p X)

def twiceMat (r p : ℕ) (X : Grid F) :=
  asMat (r+r) (p+p+r) (twins r p X)

noncomputable def unpack (F : Type) [Field F] (r : ℕ) :
    (Fin (r+r) → F) ≃ₗ[F] (Fin r → F) × (Fin r → F) :=
  (LinearEquiv.funCongrLeft F F finSumFinEquiv).trans
    (LinearEquiv.sumPiEquivProdPi F (Fin r) (Fin r) (fun _ => F))

theorem unpack_col (X : Grid F) (B : Choice r p) (u : B.Axes) :
    unpack F r ((selected (twiceMat r p X) B.encode).col (B.axis u)) =
      doubled (asMat r p X) B.left B.right B.links u := by
  have hc := cols_lt B.encode (B.axis u)
  let k := 2*(B.axis u).1.val.val+leg (B.axis u).2
  have ht : k < 2*(p+p+r) := hc
  have eval (i : Fin (r+r)) :
      (selected (twiceMat r p X) B.encode).col (B.axis u) i =
        twinCell r p X i.val k := rectangle_in _ i.isLt ht
  have a (i : Fin r) :
      (unpack F r ((selected (twiceMat r p X) B.encode).col (B.axis u))).1 i =
        twinCell r p X i.val k := eval (i.castAdd r)
  have b (i : Fin r) :
      (unpack F r ((selected (twiceMat r p X) B.encode).col (B.axis u))).2 i =
        twinCell r p X (r+i.val) k := eval (Fin.natAdd r i)
  clear eval ht hc
  apply Prod.ext
  · funext i
    rw [a]
    rcases u with ((⟨j,d⟩|j)|(⟨j,d⟩|j)) <;> (try cases d) <;>
      simp [doubled,augmented,selected,asMat,k,Choice.axis,Choice.keyLeg,
        number_left,number_right,number_link,twinCell,i.isLt,Pi.single_apply,
        Fin.ext_iff,leg] <;>
      (try split_ifs) <;> intros <;> first | rfl | omega
  · funext i
    rw [b]
    rcases u with ((⟨j,d⟩|j)|(⟨j,d⟩|j)) <;> (try cases d) <;>
      simp [doubled,augmented,selected,asMat,k,Choice.axis,Choice.keyLeg,
        number_left,number_right,number_link,twinCell,Pi.single_apply,
        Fin.ext_iff,leg] <;>
      (try split_ifs) <;> intros <;> first | rfl | omega | (congr 2; omega)

def CompletePairs (A : Mat F r p) (J : Selection p) :=
  Free A J ∧ 2*J.card = r

theorem twin_full (X : Grid F) (B : Choice r p) :
    CompletePairs (twiceMat r p X) B.encode ↔ Full (asMat r p X) B := by
  let L := (unpack F r).toLinearMap
  let e := Equiv.ofBijective B.axis B.axis_bijective
  have h :
      L ∘ (selected (twiceMat r p X) B.encode).col ∘ e =
        doubled (asMat r p X) B.left B.right B.links :=
    funext (unpack_col X B)
  rw [CompletePairs,free_iff,Full,← h,← linearIndependent_equiv e]
  apply and_congr
  · exact ⟨fun g => g.map' L (LinearMap.ker_eq_bot.mpr (unpack F r).injective),
      fun g => LinearIndependent.of_comp L g⟩
  · rw [Choice.encode_card]
    omega

end NR53
