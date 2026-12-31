import Rank2.UniformElim.Commands

/-! Transfer the pivot and height invariant through the two recursive calls. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission Elim Run Matrix

variable {h w r s t v n N b H : ℕ} {k : Kit h w} {K : Type}
  [Field K] [DecidableEq K] {g : Gauge K}
  {M : Matrix (Fin (h+h)) (Fin w) K} {P Q : Matrix (Fin w) (Fin h) K}

def Kit.Valid (k : Kit h w) (v H : ℕ) : Prop :=
  MM.Valid k.ij.code v H ∧ MM.Valid k.ii.code v H ∧ MM.Valid k.ji.code v H

abbrev Bounds (h w n N : ℕ) := Elim.SizeOK (Fin h) (Fin w) n N

theorem residual_ok (hk : k.Valid v H) (hn : Bounds h w n N)
    (hm : Origin g N b (halves M)) (hp : Pivot (halves M).toRows₁ r P) :
    Reads g (residual k).code (M,r,P)
      (Elim.residual (halves M).toRows₁ P (halves M).toRows₂)
      (52*(n*n)+2*v) (sBound N b H) := by
  let x : (Half h w).w K := (M,r,P)
  have h₀ : Meets ((Code.fst : Code (Half h w).w _).run (height g) x) M 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ha : Expr g (Code.fst.seq top.code) x (halves M).toRows₁ (13*(n*n)) (uBound N b) := by
    rw [code_top]
    exact ⟨(Code.seq_meets h₀ (Code.getRows_meets g M (Fin.castAdd h) id hn.pos hn.i hn.right)).weaken
      (by omega) (by exact Nat.zero_le _),hm.top.small⟩
  have hb : Expr g (Code.fst.seq bottom.code) x (halves M).toRows₂ (13*(n*n)) (uBound N b) := by
    rw [code_bottom]
    exact ⟨(Code.seq_meets h₀ (Code.getRows_meets g M (Fin.natAdd h) id hn.pos hn.i hn.right)).weaken
      (by omega) (by exact Nat.zero_le _),hm.bottom.small⟩
  have hp' : Expr g (Code.snd.seq .snd) x P 0 (vBound N b) :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hp.small hm.top.small hn.iN⟩
  have hz := hb.mul hp' hk.1 hn.iN hn.jN hn.iN
  have hs := hb.sub (hz.mul ha hk.2.1 hn.iN hn.iN hn.jN) hn.pos hn.i hn.right
  simp only [residual, code_call, code_diff, code_seq, code_fst, code_snd]
  exact hs.1.weaken (by omega) le_rfl

theorem merge_ok (hk : k.Valid v H) (hn : Bounds h w n N)
    (hm : Origin g N b (halves M)) (hp : Pivot (halves M).toRows₁ r P)
    (hq : Pivot (Elim.residual (halves M).toRows₁ P (halves M).toRows₂) s Q) :
    Reads g (merge k).code ((M,r,P),s,Q)
      (append (Elim.merge (halves M).toRows₁ P (halves M).toRows₂ Q))
      (91*(n*n)+6*v) (mergeBound N b H) := by
  let x : (Two h w).w K := ((M,r,P),s,Q)
  have h₀ : Meets (((Code.fst : Code (Two h w).w _).seq .fst).run (height g) x) M 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ha : Expr g ((Code.fst.seq .fst).seq top.code) x (halves M).toRows₁
      (13*(n*n)) (uBound N b) := by
    rw [code_top]
    exact ⟨(Code.seq_meets h₀ (Code.getRows_meets g M (Fin.castAdd h) id hn.pos hn.i hn.right)).weaken
      (by omega) (by exact Nat.zero_le _),hm.top.small⟩
  have hb : Expr g ((Code.fst.seq .fst).seq bottom.code) x (halves M).toRows₂
      (13*(n*n)) (uBound N b) := by
    rw [code_bottom]
    exact ⟨(Code.seq_meets h₀ (Code.getRows_meets g M (Fin.natAdd h) id hn.pos hn.i hn.right)).weaken
      (by omega) (by exact Nat.zero_le _),hm.bottom.small⟩
  have hp' : Expr g (Code.fst.seq (.seq .snd .snd)) x P 0 (vBound N b) :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hp.small hm.top.small hn.iN⟩
  have hq' : Expr g (Code.snd.seq .snd) x Q 0 (vBound N b) :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hq.small (hm.next hp).small hn.iN⟩
  have hz := hb.mul hp' hk.1 hn.iN hn.jN hn.iN
  have ht := ha.mul hq' hk.1 hn.iN hn.jN hn.iN
  have hl := hq'.sub (hp'.mul ht hk.2.2 hn.jN hn.iN hn.iN) hn.pos hn.right hn.i
  have hf := hp'.sub (hl.mul hz hk.2.2 hn.jN hn.iN hn.iN) hn.pos hn.right hn.i
  simp only [merge, code_call, code_diff, code_seq, code_fst, code_snd]
  exact (cat_expr hf hl hn.pos (by simpa using hn.right) (by simpa using hn.left)).1.weaken
    (by omega) le_rfl


theorem combine_ok (hk : k.Valid v H) (hn : Bounds h w n N)
    (hm : Origin g N b (halves M)) (hp : Pivot (halves M).toRows₁ r P)
    (hq : Pivot (Elim.residual (halves M).toRows₁ P (halves M).toRows₂) s Q) :
    Meets ((combine k).code.run (height g) ((M,r,P),s,Q))
      (r+s,append (Elim.merge (halves M).toRows₁ P (halves M).toRows₂ Q))
      (1+(91*(n*n)+6*v)) (mergeBound N b H) := by
  let count : Code (Two h w).w Index :=
    .plus (.seq .fst (.seq .snd .fst)) (.seq .snd .fst)
  have hr : Meets (count.run (height g) ((M,r,P),s,Q)) (r+s) 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu := merge_ok hk hn hm hp hq
  unfold Reads at hu
  exact (Code.pair_meets hr hu).weaken le_rfl (by omega)

theorem split_ok (hk : k.Valid v H) (hn : Bounds h w n N)
    {q : Solve h w} (hq : Correct q.code t N b H) :
    Correct (split k q).code (2*t + 156*(n*n) + 8*v + 1) N b H := by
  intro K _ _ g M hm
  have h₀ := halves_origin hm
  obtain ⟨r,P,hr,hp⟩ := hq K g _ h₀.top
  obtain ⟨s,Q,hs,hu⟩ := hq K g _ (h₀.next hp)
  have hai : Reads g top.code M (halves M).toRows₁ (13*(n*n)) 0 := by
    rw [code_top]
    exact Code.getRows_meets g M (Fin.castAdd h) id hn.pos hn.i hn.right
  have hbi := residual_ok hk hn h₀ hp
  have hc := combine_ok hk hn h₀ hp hu
  have ho := hp.merge hu
  rw [fromRows_toRows] at ho
  refine ⟨_,_,?_,rejoin ho⟩
  unfold Reads at hai hbi
  have ha := Code.seq_meets hai hr
  have hb := Code.seq_meets hbi hs
  exact (Code.keep_meets ha (Code.keep_meets hb hc)).weaken (by omega)
    (by unfold peakBound; omega)

end Rank2.UniformElim
