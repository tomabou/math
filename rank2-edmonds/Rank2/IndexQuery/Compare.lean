import Rank2.IndexTree.List
import Rank2.Large.Side
import Rank2.Large.Test
import Rank2.Internal.Val

/-! Compare two rows up to the specified scalar on a whole key range. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}
open Large Large.Flow
variable [DecidableEq K] {u₀ : t.Bank n K} {u₁ : t₁.Bank n K} {u₂ : t₂.Bank n K}
  {i j : Fin n} {c : K} {a₀ : Node n K} {E : Finset I}

open Internal.Frag
abbrev Query (n : ℕ) := Both Scalar (Node n)
def idAt (i : Fin n) : Code (Query n) Index := .toNat (atIdx (.seq .snd .snd) i)
def pivotAt (i : Fin n) : Code (Query n) Scalar := atIdx (.seq .snd .fst) i

def verify (i j : Fin n) : Code (Query n) Flag :=
  .cond (.isZero .fst) (.isZero (pivotAt i)) <|
    both (both (.le (idAt i) (idAt j)) (.le (idAt j) (idAt i)))
      (.isZero (.sub (pivotAt i) (.mul .fst (pivotAt j))))

def Aligned (X : Matrix (Fin n) I K) (S : Finset I) (i j : Fin n) (c : K) :=
  ∀ e ∈ S, X i e = c * X j e

omit [DecidableEq I] in
theorem verify_value (hs : Stamp g h X S a₀) (i j : Fin n) (c : K) :
    val (verify i j) (c,a₀) = true ↔ Aligned X S i j c := by
  by_cases hc : c = 0
  · simp [verify,Aligned,pivotAt,hc,hs.zero i]
  · simp only [verify,Aligned,val_cond,val_isZero,val_fst,decide_eq_true_eq,hc,ite_false]
    rw [val_both,val_both,val_le,val_le,decide_eq_true_eq,decide_eq_true_eq]
    simp only [decide_eq_true_eq,val_isZero,val_fst,idAt,val_toNat,val_atIdx,val_seq,val_snd,pivotAt,val_sub,val_mul,
      sub_eq_zero,hs.rel i j hc]
    rw [← le_antisymm_iff,Fin.val_inj]

def checkH (h : ℕ) := 128*(h+1)

omit [DecidableEq I] in
theorem verify_ok (hs : Stamp g h X S a₀) (i j : Fin n) (hc : height g c ≤ h) :
    Tests (verify i j) (height g) (c,a₀) (Aligned X S i j c) 128 (checkH h) := by
  have hl : Low g h (Query n) (c,a₀) := ⟨hc,hs.1,fun _ => trivial⟩
  have hp := Cost.static (A:=Query n) (x:=(c,a₀)) (verify i j) hl
  have hb : cap (verify i j) ≤ 128 := by
    simp [cap,verify,both,pivotAt,idAt,atIdx,Code.sub,Code.mul]
  exact ⟨_,verify_value hs i j c,hp.run.weaken hb (Nat.mul_le_mul_right _ hb)⟩

end Tree
end Rank2.Keys

