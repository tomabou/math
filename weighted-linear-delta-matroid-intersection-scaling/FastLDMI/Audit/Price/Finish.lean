import FastLDMI.Audit.Price.Cycle

/-! # Joining the sign, the refinement loop and the two final projections -/

namespace FastLDMI.Audit.Price
open LDMI Numeric Numeric.Entry Global
open History
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700

variable {K : Type} [Field K] [DecidableEq K] {m i t W : ℕ}
    {p : Global.Bank m i K} {v : Global.Vouchers} {k : Global.Prices}
    {h : 0 < m} {j : Page p} {l : List (Page p)} {A : Dual.Instance i K}
    {a : Scaling.Arg (Dual.Instance i K) i}
    {y old : Dual.Result m i (Global.Slot m i K)}
open Scaling Scaling.Driver Scaling.DigitSteps
variable {u z z' : StageAt m i K} {t' : ℕ}
    (bank : Covered p v k)


omit [Field K] [DecidableEq K] in
theorem compose {P : Solver m i K} {X Y Z : Type} {r : Task X Y} {s : Task Y Z}
    {F : Script P r} {G : Script P s} {x : X} {y : Y} {z : Z} {l d : Log P}
    (x₁ : Scaling.DigitSteps.execute F x y l) (x₂ : Scaling.DigitSteps.execute G y z d) :
    ∃ t, Scaling.DigitSteps.execute (.seq F G) x z t ∧ keys t = keys l ++ keys d := by
  refine ⟨_,⟨_,_,_,x₁,x₂,rfl⟩,?_⟩
  rw [keys_append,keys_append,keys_pass,List.append_nil]

omit [Field K] [DecidableEq K] in
theorem final_pair {P : Solver m i K} {out : Stage (Dual.Instance i K) (Reply m i K) i}
    {b c : Log P} {start : Stage (Dual.Instance i K) (Reply m i K) i}
    (left : Scaling.DigitSteps.execute (startup P) a start b)
    (right : During (refiningCode _ _ _) (Scaling.DigitSteps.execute (advanceScript P)) start out c) :
    ∃ ans log, Scaling.DigitSteps.execute (optimizer P) a ans log ∧
      keys log = .first (argument start.1) :: keys c := by
  obtain ⟨_,x,e⟩ := compose left
    (G:=.loop (refiningCode _ _ _) (advanceScript P)) (z:=out) (d:=c) right
  have u : Scaling.DigitSteps.execute (P:=P)
      (.localOp (finishCode _ _ _)) out (eval (finishCode _ _ _) out).value
      (embed P (eval (finishCode _ _ _) out).log) := ⟨rfl,rfl⟩
  obtain ⟨_,y,f⟩ := compose x u
  let z := (eval (finishCode _ _ _) out).value
  have v : Scaling.DigitSteps.execute (P:=P)
      (.localOp (extract _ _)) z (eval (extract _ _) z).value
      (embed P (eval (extract _ _) z).log) := ⟨rfl,rfl⟩
  obtain ⟨_,i,g⟩ := compose y v
  refine ⟨_,_,i,?_⟩
  rw [g,f,e,keys_embed,keys_embed,keys_start left,List.append_nil,List.append_nil]
  rfl

include bank in
theorem solver_pair {answer answer' : Fin i → Bool}
    (r : Recorded h p A l a answer t) (g : optimize (locked h p) a answer' t') :
    ∃ ans log, Scaling.DigitSteps.execute (optimizer (Raw.routines h p)) a ans log ∧
      List.Forall₂ (Matches h) (keys log) l := by
  obtain ⟨j,s,rfl,_,_,_,⟨_,_,_,⟨_,_,_,x,tail,_⟩,_,_⟩,_,_⟩ := r
  obtain ⟨_,_,_,⟨_,_,_,⟨_,_,_,y,rest,_⟩,_,_⟩,_,_⟩ := g
  obtain ⟨rfl,z⟩ := boot_pair bank x y
  obtain ⟨_,d,w⟩ := loop_pair bank tail rest
  obtain ⟨_,b,_⟩ := (script_iff (startup (Raw.routines h p)) _ _ _).mp
    (lowerStart (Raw.mounts h p) y)
  obtain ⟨_,_,exec,eq⟩ := final_pair b d
  refine ⟨_,_,exec,?_⟩
  rw [eq]
  exact .cons z w

end FastLDMI.Audit.Price
