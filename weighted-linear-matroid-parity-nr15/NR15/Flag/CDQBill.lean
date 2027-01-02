import NR15.Flag.CDQ

/-! One uniform code realizes every such computation. The height
can be supplied as data and is not specialized into the program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.CDQ
open NR53 NR15.Run
variable {F X : Type} [Field F] [DecidableEq F]
    {base : Row X X} {cross : Row (X × X) X} {take : X → X}
    {l r : Code F X X} {m : Code F (X × X) X}


theorem bill (f : Fixed F take) (a : Bill F base) (b : Bill F cross) :
    Bill F (fun (x : X × ℕ) y t => Route take base cross x.2 x.1 y t) := by
  obtain ⟨R,r,g⟩ := f
  obtain ⟨l,L,h⟩ := a
  obtain ⟨m,M,k⟩ := b
  let K := L+R+M+20
  refine ⟨code l r m,K,?_⟩
  rintro ⟨x,n⟩ y t (u : Route take base cross n x y t)

  induction u with
  | leaf v w =>
    rw [zero]
    refine ⟨(h w).1,?_⟩
    dsimp [K]
    push_cast
    nlinarith only [v,(h w).2,Nat.cast_nonneg (α:=ℝ) R,Nat.cast_nonneg (α:=ℝ) M]
  | @node n x w v y t u z e p c q hp hq =>
    rw [step]
    dsimp only
    rw [(g x).1,hp.1,(k c).1]
    refine ⟨hq.1,?_⟩
    have r₀ : ((r.run x).2 : ℝ) ≤ R := Nat.cast_le.mpr (g x).2
    unfold K at *
    push_cast at *
    nlinarith only [e,r₀,(k c).2,hp.2,hq.2,Nat.cast_nonneg (α:=ℝ) L,
      Nat.cast_nonneg (α:=ℝ) R]

end NR15.Flag.CDQ
