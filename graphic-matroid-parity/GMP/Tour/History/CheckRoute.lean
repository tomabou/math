import GMP.Tour.History.Route

/-!
# Scalar checking of the two directions of a history lookup
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

variable {E F : Type} [Field F] [DecidableEq F]
    {q : E → Request} {x : E → ℕ} {p : E → Route}

theorem checkedDoubled : Checked F doubled := by
  have mv : Move F (fun z : ℕ × ℕ × ℕ => (z.2.1,z.2.2)) := .snd
  have op : Checked F (fun z : ℕ => Cost.mul z 2) :=
    .observe (.idx .mul .arg (.lit .index 2))
  have work := checkedLoop (E := ℕ) (S := ℕ) (body := fun _ _ z => Cost.mul z 2)
    .arg (Checked.input mv (.frame op))
  have ok := Checked.input (.save .index (.lit .index 1)) (Checked.output work .snd)
  exact ok

theorem checkedRead (hq : View F q) (hx : View F x) (hp : View F p) :
    Checked F (fun z : E × Store => keep z (readStep z.2 (q z.1) (x z.1) (p z.1))) := by
  have yes := checkedCross (.snd (.snd (.snd hp))) (.fst hq) (.snd (.snd hq)) hx
  unfold readStep
  apply branchKeep
  · exact .value .bit (.fst (.comp (.fst .arg) hp))
  · exact yes
  have out : Move F (fun z : E × Store => (z,x z.1)) :=
    .save .index (.comp (.fst .arg) hx)
  exact .value out

theorem checkedTick (hq : View F q) :
    Checked F (fun z : ℕ × (E × Store) × State =>
      keep z.2.1 (tick (q z.2.1.1) z.2.1.2 z.1 z.2.2)) := by
  have choose : Expr F (fun z : Request × ℕ × State => route z.1 z.2.1 z.2.2) := by
    certify_cost
  unfold tick
  apply letKeep
  · exact .input (.pair (.comp (.fst (.fst (.snd .arg))) hq)
      (.pair (.fst .arg) (.snd (.snd .arg)))) choose
  let X := ((ℕ × E) × State) × Route
  have src : View F (fun z : X => z.1.1.2) := by certify_cost
  have read := checkedRead (.comp src hq) (.snd (.snd (.snd (.fst .arg)))) (.snd .arg)
  have mv : Move F (fun z : (ℕ × (E × Store) × State) × Route =>
      ((((z.1.1,z.1.2.1.1),z.1.2.2),z.2),z.1.2.1.2)) := by certify_cost
  have out : Move F (fun z : (X × Store) × ℕ =>
      ((z.1.1.1.1.2,z.1.2),z.1.1.2.2.1,z.1.1.2.2.2.1,z.2)) := by certify_cost
  exact .input mv (.pipe read (.value out))

private theorem invokeDoubled {X Y : Type} {i : E → ℕ} {e : E → X} {f : E → ℕ → Run Y}
    (hi : View F i) (h : Checked F (fun z : E × ℕ => keep (e z.1) (f z.1 z.2))) :
    Checked F (fun z => keep (e z) (Cost.bind (doubled (i z)) (f z))) :=
  .invoke .index hi checkedDoubled h

theorem checkedTravelTo (hq : View F q) (hx : View F x) :
    Checked F (fun z : E × Store => keep z (travelTo z.2 (q z.1) (x z.1))) := by
  have startExpr : Expr F (fun z : Request × ℕ × ℕ => start z.1 z.2.1 z.2.2) := by
    certify_cost
  unfold travelTo
  apply letKeep
  · exact .idx .add (.fst (.comp (.fst .arg) hq)) (.lit .index 1)
  apply invokeDoubled (.fst (.comp (.fst (.fst .arg)) hq))
  apply letKeep
  · have src : View F (fun z : ((E × Store) × ℕ) × ℕ => z.1.1.1) := by certify_cost
    exact .input (.pair (.comp src hq) (.pair (.snd .arg) (.comp src hx))) startExpr
  have mv : Move F (fun z : (((E × Store) × ℕ) × ℕ) × State =>
      (((z.1.1.1.1,z.1.1.2),z.1.1.1.2),z.2)) := by certify_cost
  have work := checkedLoop (E := (E × ℕ) × Store) (S := State)
    (body := fun i z => tick (q z.1.1) z.2 i) (.snd (.fst .arg))
    (checkedTick (.comp (.fst .arg) hq))
  have out : Move F (fun z : ((E × ℕ) × Store) × State =>
      ((z.1.1.1,z.1.2),z.2.2.2)) := by certify_cost
  exact .input mv (.pipe work (.value out))

end GMP.Tour.History
