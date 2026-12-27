import WLMI.ThreadBits.LoopJet

/-! # A sampled bit matrix, one phase and a final projection -/
noncomputable section
namespace WLMI.ThreadBits
open History LV Model
open Twin (tree draw Link same pair vec)
variable {K X Y Z U : Type} [Field K] [DecidableEq K]
    {C : Machine K} {I : Link X X} {J : Link Y Y}
    {n l t j a b : ℕ}

abbrev coinLink (n l : ℕ) := Twin.vec (Fin l) (Twin.vec (Fin n) (Twin.same (A:=Bool)))

def savedJet {f : X × Bits n l → Y} {g : (X × Bits n l) × Z → U}
    (A : Build K f a) (D : Cmd K Y Z) (E : Build K g b) : Jet K X U :=
  ⟨_,bits n l,.seq (.pair (.atom .copy) (.seq A.program D)) E.program⟩

theorem JTrace.saved {f : X × Bits n l → Y} {g : (X × Bits n l) × Z → U}
    (A : Build K f a) (D : Cmd K Y Z) (E : Build K g b)
    (ha : Twin.Program C.link (pair I (coinLink n l)) J A.program A.program)
    (x : X) (P : U → Prop) (ht : PivotBits.TraceCheck.plain (tree A.program))
    (he : PivotBits.TraceCheck.plain (tree E.program))
    (hs : ∀ v, C.safe j (tree D) (J.repr (f (x,v))) ∧ P (g ((x,v),(D.run (f (x,v))).1))) :
    JTrace C j (savedJet A D E) (I.repr x) ∧
    ∀ v : (savedJet A D E).Space, P (Height.Flow.out (savedJet A D E) x v) := by
  constructor
  · intro ξ
    obtain ⟨v,hv⟩ := Setup.loaded (Twin.Proofs.WLMI.LV.bits n l) ξ
    change C.safe _ _ (.prod _ ((draw (LV.bits n l)).load ξ))
    rw [hv]
    exact C.seq (C.pair (C.free rfl)
      (Runs.use _ (Runs.plain ht (C.repr (p:=A) ha (x,v))) (hs v).1)) (C.free he)
  · intro v
    change P ((Cmd.seq (.pair (.atom .copy) (.seq A.program D)) E.program).run (x,v)).1
    rw [surround A D E]
    exact (hs v).2

end WLMI.ThreadBits
end
