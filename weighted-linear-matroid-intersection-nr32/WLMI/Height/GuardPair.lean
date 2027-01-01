import WLMI.Height.GuardDense
import WLMI.Height.Protected

/-! # Rank tests for the implicit two-panel inverse -/
noncomputable section
namespace WLMI.Height.Test
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build
variable {K : Type} [Field K] [DecidableEq K] {n m r t : ℕ}

theorem image_regular {H : Sq K n} (X : Mat K n r) (h : H.det ≠ 0) :
    image X (H⁻¹ * X) = true := by
  rw [image_iff]
  intro he
  calc X = H * (H⁻¹ * X) := by
          rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr h),Matrix.one_mul]
       _ = 0 := by rw [he,Matrix.mul_zero]

theorem pair_rank {X U : Mat K n r} {Y V : Mat K r n}
    {H : Sq K n} (h : 1 + (X*Y+U*V) = H) :
    let W := Wood.pair X U Y V
    (image X W.1 && image U W.2) = true ↔ H.det ≠ 0 := by
  dsimp only
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hx,hu⟩ hz
    have ht : (1 + Wood.stack Y V * Wood.side X U).det = 0 := by
      rw [det_one_add_mul_comm,Wood.times,h,hz]
    have hi := Matrix.nonsing_inv_apply_not_isUnit (1 + Wood.stack Y V * Wood.side X U) (by rw [ht];simp)
    have he : Wood.pair X U Y V = (0,0) := by
      simp only [Wood.pair,hi,Matrix.mul_zero]
      rfl
    rw [he,image_iff] at hx hu
    rw [hx rfl,hu rfl,Matrix.zero_mul,Matrix.zero_mul,add_zero,add_zero] at h
    simp [← h] at hz
  · intro hd
    rw [Wood.pair_ok h hd]
    exact ⟨image_regular X hd,image_regular U hd⟩

def combo (z : Wood.Both K n r r) :=
  let W := Wood.pair z.1 z.2.1 z.2.2.1 z.2.2.2
  image z.1 W.1 && image z.2.1 W.2

def comboCode (T : Kit K n r t) :
    Build K (@combo K _ _ n r) (500*t) := by
  apply Build.limit
  · let a := atom (.fst (X:=Wood.Both K n r r) (Y:=Mat K n r × Mat K n r)) (K:=K)
    let b := atom (.snd (X:=Wood.Both K n r r) (Y:=Mat K n r × Mat K n r)) (K:=K)
    apply share (p:=T.two) (g:=fun z w => image z.1 w.1 && image z.2.1 w.2)
    exact Reduce.both ((pair a.proj₁ b.proj₁).seq imageCode)
      ((pair a.proj₂.proj₁ b.proj₂).seq imageCode)
  · have h := T.base
    ring_nf at h ⊢
    rw [max_eq_left (by omega)]; omega

def lists (f : Fin r → Fin n) (a : Colors n) := Reduce.every fun i =>
  if a i then (if Reduce.every (fun j => if decide (f j = i) then false else true)
    then false else true) else true

theorem lists_iff (f : Fin r → Fin n) (a : Colors n) :
    lists f a = true ↔ Wood.Lists f a := by
  unfold lists Wood.Lists
  rw [Reduce.every_true]
  apply forall_congr'
  intro i
  cases hi : a i <;> simp [Reduce.every_true]

def listsCode : Build K (fun z : (Fin r → Fin n) × Colors n => lists z.1 z.2)
    (200*(n+1)*(r+1)) := by
  apply Build.limit
  · unfold lists
    apply Reduce.everyCode
    apply branch
    · chrom
    · apply branch
      · apply Reduce.everyCode
        apply branch
        · apply ntag <;> chrom
        · exact atom .no
        · exact atom .yes
      · exact atom .no
      · exact atom .yes
    · exact atom .yes
  · norm_num; ring_nf
    omega

abbrev TestPlan (K : Type) (n r : ℕ) := Pack K n r × Board K n r

def planned (z : TestPlan K n r) :=
  lists z.2.slots z.2.active && image z.1.1 z.2.X && image (Wood.cols z.2.slots) z.2.Z

theorem planned_iff (A : Pack K n r) (a : Colors n) (y : Vec K n) (f : Fin r → Fin n) :
    planned (A,Skin.setup A a y f) = true ↔ (anchor A a y).det ≠ 0 ∧ Wood.Lists f a := by
  rw [planned,Bool.and_eq_true,Bool.and_eq_true]
  change (lists f a = true ∧ _) ∧ _ ↔ _
  rw [lists_iff,and_assoc,← Bool.and_eq_true]
  constructor
  · rintro ⟨hf,hm⟩
    exact ⟨(pair_rank (anchor_formula hf)).mp hm,hf⟩
  · rintro ⟨hd,hf⟩
    exact ⟨hf,(pair_rank (anchor_formula hf)).mpr hd⟩

def plannedCode : Build K (@planned K _ _ n r) (1000*(n+1)*(r+1)) := by
  let a := atom (.fst (X:=Pack K n r) (Y:=Board K n r)) (K:=K)
  let b := atom (.snd (X:=Pack K n r) (Y:=Board K n r)) (K:=K)
  let f := b.proj₂.proj₂.proj₂.proj₁
  apply Build.limit
  · exact Reduce.both (Reduce.both
      ((pair f b.proj₂.proj₂.proj₂.proj₂.proj₁).seq listsCode)
      ((pair a.proj₁ b.proj₁).seq imageCode))
      ((pair (f.seq Wood.colsCode) b.proj₂.proj₂.proj₁).seq imageCode)
  · ring_nf
    repeat rw [max_eq_left (by omega)]
    omega

end WLMI.Height.Test
end
