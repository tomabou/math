import NR53.ElimCode
import NR53.Blank

/-! P.2 with arbitrary positive dimensions. The input width t includes
any columns carried along, e.g. a copy of the identity matrix. -/
set_option autoImplicit false
namespace NR53.Elim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

theorem double_bill (hs : 2 ≤ s) :
    ∃ k : ℕ, ∀ n t n' t' : ℕ, n' ≤ 2*n → t' ≤ 2*t →
      wideTime s n' t' ≤ k * wideTime s n t := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2:ℝ)^(s-1)*2)
  refine ⟨k,fun n t n' t' hn ht => ?_⟩
  unfold wideTime
  have a : (n':ℝ) ≤ 2*n := by exact_mod_cast hn
  have b : (t':ℝ) ≤ 2*t := by exact_mod_cast ht
  calc
    _ ≤ (2*(n:ℝ))^(s-1)*(2*t) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) a (by linarith)) b
        (by positivity) (by positivity)
    _ = ((2:ℝ)^(s-1)*2)*((n:ℝ)^(s-1)*t) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk.le (by positivity)

theorem paid_eliminate (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (n w t : I → ℕ) (X : I → Grid F)
    (hn : ∀ i, 0 < n i) (hw : ∀ i, w i ≤ t i) (ht : ∀ i, n i ≤ t i) :
    Paid F (fun i => ((n i,w i,t i),X i))
      (fun i => eliminate (n i) (w i) (t i) (X i))
      (fun i => wideTime s (n i) (t i)) := by
  let a := fun i => ((n i,w i,t i),X i)
  let T := fun i => wideTime s (n i) (t i)
  have h := wide_budget hn ht hs.le
  have side (i : I) : 2^depth (n i) ≤ 2*n i := pad_side (by decide) (hn i)
  let task : I → Instance F := fun i =>
    ⟨depth (n i),w i,t i+n i,rectangle (n i) (t i) (X i),
      (hw i).trans (Nat.le_add_right _ _),
      (side i).trans (by have := ht i; omega)⟩
  have u := Fixed.var (F := F) (X := Args F)
  have src := Paid.input (F := F) (a := a) (T := T)
  have v := Fixed.var (F := F) (X := (Args F × ℕ) × ℕ)
  have copy := Fixed.payRect u.fst.fst u.fst.snd.snd
    ((v.fst.fst.snd.get v.fst.snd).get v.snd) a h
    (fun i => wide_box (hn i) (ht i) hs.le)
  obtain ⟨C,code⟩ := size_code F (by decide : 1 < 2) 1
  have dims := src.fst.fst.seq (code.paid n (2*C) (T := T) (by
    intro i
    have e := (wide_box (hn i) (ht i) hs.le).1
    push_cast
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by unfold T; linarith [h i]) (Nat.cast_nonneg _)))
  have width := (u.fst.snd.snd.inc u.fst.fst).paid a h
  have pre : Paid F a (fun i => ((task i).arg,(task i).d)) T :=
    ((dims.fst.fst.pair (src.fst.snd.fst.pair width)).pair copy).pair dims.snd
  obtain ⟨k,hk⟩ := double_bill hs.le
  exact pre.seq (((Instance.compiled P hs).pull task).grow k
    (fun i => hk _ _ _ _ (side i) (by change t i+n i ≤ 2*t i; have := ht i; omega)))

end NR53.Elim
