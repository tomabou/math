import WLMI.ThreadBits.ReaderReplay

/-! # The outer seek handler, including an empty or truncated result -/
noncomputable section
namespace WLMI.ThreadBits.Readers
open WLMI.Model WLMI.Flow
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link Program pair vec stack opt same)
variable {K U V P X Y Z Q : Type} [Field K] [DecidableEq K] {C : Machine K}
    {ε ρ j n t u h b : ℕ}
    {I : Link U U} {D : U → Prop} {J : Link X X} {S : X → Prop}
    {H : Link Y Y} {A : Y → Prop} {W : Link Z Z} {B : Z → Prop}
    {G : Link V V} {E : Link Q Q} {F : Q → Prop} {T : Link P P} {R : P → Prop}

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open WLMI.Chase

theorem handler {r : Handler K U n h ε t}
    (L : Laws C) (hm : Twin.Records.WLMI.Chase.Handler C.link I r r)
    (hp : Piped C j I D (Twin.sum same same) r.pipeline)
    (ha : plain (tree r.read.program))
    (v : ℕ) (x : U × ℕ) (hx : D x.1) :
    C.safe j (tree (r.code v).program) ((pair I same).repr x) := by
  have hs : Place C I (Twin.sum same same) r.site :=
    ⟨Twin.Proofs.WLMI.Chase.Handler.site C.link I r r hm,
      cat (fork (cat rfl ha) rfl) rfl⟩
  have hi : Fixed C I (Twin.sum same same) r.firstNode :=
    ⟨Twin.Proofs.WLMI.Chase.Handler.firstNode C.link I r r hm,rfl⟩
  have hb : plain (tree (r.beginCode v).program) := cat (cat ha rfl) (rows r.hn v)
  have hw : plain (tree r.stateCode.program) := by
    repeat first | exact ha | apply fork | apply cat | rfl
  apply C.seq _ (C.free (replay (Buffers.balanced _ _ _) (Buffers.balanced _ _ _)))
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free hw)
  exact Runs.use _ ((Runs.plain (A:=.atom .fst) rfl (C.out_fst _)).pair
    ((Runs.plain (A:=.atom .fst) rfl (C.out_fst _)).seq
      (Runs.plain hb (C.repr (p:=r.beginCode v)
        (Twin.Proofs.WLMI.Chase.Handler.beginCode C.link I r r hm v) x.1))))
    (hp.pipeline hs hi L (r.traceIn v x) hx)

end WLMI.ThreadBits.Readers
end
