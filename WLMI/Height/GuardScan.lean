import WLMI.Height.GuardPair

/-! # The support test on the narrow factors and exceptional slots -/
noncomputable section
namespace WLMI.Height.Test
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build

variable {K : Type} [Field K] [DecidableEq K] {n m r t : ℕ}

/-- Even padding slots referring to the same active label store its
same column after the change of coordinates. -/
def SlotAgreement (C : Board K n r) : Prop :=
  ∀ k, C.active (C.slots k) = true → ∀ i, C.edge i (C.slots k) = C.Z i k

omit [DecidableEq K] in
theorem repeated {A : Pack K n r} {a : Colors n} {y : Vec K n} {f : Fin r → Fin n}
    (hf : Wood.Lists f a) (hd : (anchor A a y).det ≠ 0) :
    SlotAgreement (Skin.setup A a y f) := by
  let C := Skin.setup A a y f
  have hz : C.Z = (anchor A a y)⁻¹ * Wood.cols f := by
    simp only [C,Board.Z,Skin.setup,Wood.pair_ok (anchor_formula hf) hd]
  intro k hk i
  change C.edge i (f k) = C.Z i k
  obtain ⟨j,hj,hj'⟩ := Wood.locate_ok f (i:=f k) ⟨k,rfl⟩
  rw [Board.edge_on (C:=C) hj hj' hk,hz]
  simp only [Matrix.mul_apply,Wood.cols,Matrix.of_apply,hj']

def diagonalOK (C : Board K n r) (p : Wt n) (z : Price n) :=
  Reduce.every fun j =>
    decide (0 ≤ p j) && if C.active j then decide (Board.rd z j = p j)
    else decide (Board.bl z j = p j) &&
      (if decide (C.beta j = 0) then true else decide (Board.bl z j = Board.rd z j))

def spots (C : Board K n r) (p : Wt n) (z : Price n) :=
  Reduce.every fun k => if C.active (C.slots k) then
    Reduce.every fun i =>
      entry (C.Z i k - C.beta (C.slots k) * (1 : Sq K n) i (C.slots k)) (p i)
        (Board.bl z (C.slots k))
    else true

def check (C : Board K n r) (p : Wt n) (z : Price n) (M : Sq K r) (w : Wt r) :=
  diagonalOK C p z && spots C p z && upper (C.X*M) p w

theorem check_iff {C : Board K n r} (p : Wt n) (z : Price n) (M : Sq K r) (w : Wt r)
    (hf : Wood.Lists C.slots C.active) (hu : SlotAgreement C) :
    check C p z M w = true ↔ Check C p z M w := by
  simp only [check, Bool.and_eq_true,upper_iff,diagonalOK,spots,Reduce.every_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hd,ht⟩,hx⟩
    refine ⟨fun i => (hd i).1,hx,?_,?_⟩
    · intro j hj
      refine ⟨by simpa [hj] using (hd j).2,?_⟩
      obtain ⟨k,rfl⟩ := hf j hj
      intro i hi
      rw [hu k hj i] at hi
      have hh := ht k
      rw [ite_eq_left hj, Reduce.every_true] at hh
      exact (entry_iff _ _ _).mp (hh i) hi
    · intro j hj
      by_cases h : C.beta j = 0 <;> simpa [hj,h] using (hd j).2
  · intro h
    refine ⟨⟨?_,?_⟩,h.left⟩
    · intro j
      refine ⟨h.nn j,?_⟩
      cases hj : C.active j
      · by_cases he : C.beta j = 0 <;> simpa [he] using h.cold j hj
      · simpa using (h.hot j hj).1
    · intro k
      cases hj : C.active (C.slots k)
      · rfl
      rw [ite_eq_left rfl,Reduce.every_true]
      intro i
      rw [entry_iff,← hu k hj i]
      exact (h.hot _ hj).2 i


abbrev ScanIn (K : Type) (n r : ℕ) := Board K n r × Wt n × Price n

def diagCode : Build K (fun z : ScanIn K n r => diagonalOK z.1 z.2.1 z.2.2)
    (800*(n+1)) := by
  apply Build.limit
  · unfold diagonalOK
    apply Reduce.everyCode
    simp only [Board.bl,Board.rd,Board.beta,Board.active]
    apply Reduce.both
    · apply rle <;> chrom
    · apply branch
      · chrom
      · chrom
      · apply Reduce.both
        · chrom
        · apply branch
          · apply isZero; chrom
          · exact atom .yes
          · chrom
  · norm_num; ring_nf; omega

def spotsCode : Build K (fun z : ScanIn K n r => spots z.1 z.2.1 z.2.2)
    (800*(n+1)*(r+1)) := by
  apply Build.limit
  · unfold spots entry
    apply Reduce.everyCode
    simp only [Board.bl,Board.slots,Board.active,Board.Z,Board.beta,one_apply]
    apply branch
    · chrom
    · apply Reduce.everyCode
      apply branch
      · apply isZero; apply ksub
        · chrom
        · apply kmul <;> chrom
      · exact atom .yes
      · apply rle <;> chrom
    · exact atom .yes
  · norm_num; ring_nf
    repeat rw [max_eq_left (by omega)]
    ring_nf; omega

def checkCode (T : Kit K n r t) :
    Build K (fun z : TrimIn K n r => check z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (2500*t) := by
  let a := atom (.fst (X:=Board K n r) (Y:=Wt n × Price n × Sq K r × Wt r)) (K:=K)
  let b := atom (.snd (X:=Board K n r) (Y:=Wt n × Price n × Sq K r × Wt r)) (K:=K)
  let v := pair a (pair b.proj₁ b.proj₂.proj₁)
  apply Build.limit
  · exact Reduce.both (Reduce.both (v.seq diagCode) (v.seq spotsCode))
      ((pair (times T.front a.proj₁ b.proj₂.proj₂.proj₁)
        (pair b.proj₁ b.proj₂.proj₂.proj₂)).seq upperCode)
  · have h := T.base
    ring_nf at h ⊢
    repeat rw [max_eq_left (by omega)]
    omega

end WLMI.Height.Test
end
