import NR53.HeraldAccess

/-! The entry tests and the two modes of the first inbox use the same policy on all scalar indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open Front Panel Scope OrderTree Front.Look Splice Recall
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Data F} {p : Tablet F} {b : Directory} {m : Manual F} {h : Splice.Settings F}
  {f f' : LineUp F} {s : ShiftSource F} {z : Pause F} {d : Ids}
  {i j k l t : ℕ}
open Front.Look.ScanEnv
variable {c c' : Reserve.Config F} {g : Splice.Settings F} {d₁ : Ids} {ℓ : ℕ}
  {w : Queue F} {u : Badge} {r : Mem ℕ} {q : Mem Bool}

section
variable (e : ScanSame c h.1.2)

include e

theorem same_direct (w : Queue F) (r : Mem ℕ) (v : Mem Bool) (d : Ids) :
    directPass w (rulesOf (changeDesk h c)) r v d = directPass w (rulesOf h) r v d := by
  unfold directPass
  apply congrArg (deliver r silent d)
  funext i
  simp only [Reserve.entryAt,same_allowed e]
  simp only [indirect,localQueue,rulesOf,dispatchFor,changeDesk,e.rate,e.shape]
  all_goals rfl

theorem same_mail (w : Queue F) (r : Mem ℕ) (v : Mem Bool) (old next : Mem ℕ) (d : Ids) :
    notifyRank w (rulesOf (changeDesk h c)) r v old next d =
      notifyRank w (rulesOf h) r v old next d := by
  simp only [notifyRank,same_direct e]
  apply congrArg (deliver _ _ d)
  funext i
  simp only [relayAt,same_allowed e]
  simp only [indirect,rulesOf,dispatchFor,changeDesk,e.rate]
  all_goals rfl

theorem same_prepare (op : Bool) (a : Data F) (b : Directory)
    (z : Pause F) (i : ℕ) (v : Mem Bool) (d : Ids) :
    prepare op a (changeDesk h c) b z i v d = prepare op a h b z i v d := by
  simp only [prepare,openingLine,finalLine,openingMail,finalMail,same_priority e,
    same_mail e,same_direct e]
  simp only [changeDesk,e.shape]

theorem same_intake (z : Pause F) (f : LineUp F) (ℓ : ℕ)
    (v : Mem Bool) (d : Ids) (t j : ℕ) :
    intakePrice z f (changeDesk h c) ℓ v d t j = intakePrice z f h ℓ v d t j := by
  have u (q : Reserve.Index) : quantity q c v = quantity q h.1.2 v := by
    funext i
    simp only [quantity,localCost,e.shape]
  simp only [intakePrice,lineTime,lineRate,loadPrice,volume,scaleProbe,changeDesk,e.shape,u]

end

/-! The opening and terminal branches tolerate a different physical configuration under exactly the same fee. -/
set_option maxHeartbeats 1000000 in
theorem switch_grant (F : Type) [Field F] [DecidableEq F] (op : Bool) :
    ∃ (p : Code F (Request F) (Pause F)) (C : ℕ),
      ∀ {a : Data F} {h : Splice.Settings F} {v : Plate F} {ℓ : ℕ}
        {b : Directory} {z : Pause F} {n : ℕ} {d : Ids} {s : ShiftSource F} {i : ℕ}
        {y : Mem Bool} {f' : LineUp F} {l t j : ℕ} {L : ShiftSource F},
      ScanSame L.1 h.1.2 → shiftsOf L = shiftsOf s →
      let f := prepare op a h b z i y d
      Route a b h f.1.1 f f' l t j → a.2.2.1 = shine ℓ v → 1 ≤ h.1.2.2.2.2 →
      l ≤ maxTrips a h f n →
      let r := p.run (request a (changeDesk h L.1) v ℓ b z n d (L) i y)
      r.1 = returnTo op a s f' z i ∧
      r.2 ≤ C * intakePrice z f h ℓ (selectedFlags op y) d t j := by
  obtain ⟨p,C,q⟩ := grant_program F op
  refine ⟨p,C,?_⟩
  intro a h v ℓ b z n d s i y f' l t j L eq sh f r e u k
  have d₀ := same_prepare eq op a b z i y d
  have t₀ := q (a:=a) (b:=b) (z:=z) (h:=changeDesk h L.1) (n:=n) (d:=d)
    (s:=L) (i:=i) (y:=y) (v:=v) (ℓ:=ℓ) (f':=f') (l:=l) (t:=t) (j:=j)
    (by rw [d₀];exact r.switch eq) e
    (by change 1 ≤ L.1.2.2.2;rw [eq.shape];exact u)
    (by rw [d₀,same_limit eq];exact k)
  dsimp only at t₀ ⊢
  rw [d₀,same_intake eq,returnTo,renameOutput,sh] at t₀
  exact t₀

end NR53.Reserve.Bundle
