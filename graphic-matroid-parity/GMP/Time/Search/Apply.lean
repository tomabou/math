import GMP.Time.Search.Issued

/-!
# Physical edits for an issued mutation

The pivot flag is the presence of a positive bud identifier. Existing
labels keep their codes across every operation, even a fresh insertion.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Probe

def revise (z : Change.Plan × Witness) : Run Witness :=
  branch (Cost.eq z.1.bud 0)
    (fun _ => ret z.2)
    (fun _ => patch (z.1.pivot,z.2))

theorem revise_checked : Checked Bit revise := by certify_cost [patch_checked]

theorem revise_cost (d : Change.Plan) (a : Rows) (p : Codes) :
    (revise (d,a,p)).2 ≤ 192 := by
  have := patch_cost d.pivot a p
  by_cases e : d.bud = 0
  · simp [revise,branch,ret,Cost.eq,e]
  simp only [revise,branch,ret,Cost.eq,decide_eq_false e,Bool.false_eq_true,ite_false]
  omega

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {p : Codes} {a : Rows} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool}
  {u : Node n m → Physical.Code (Node n m)}

abbrev baseAt (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) :=
  Reverse.chartAt G.matrix s (2*m+n)

theorem Action.revise (act : Action G.matrix s t k x y w d xs live)
    (T : Tree.Chart G s a) (hs : UMP.Independent G.matrix s)
    (h : Stores p u) (a0 : Physical.Chart (config G.matrix s) (baseAt G s) t u) :
    let e := Change.revise (d,a,p)
    e.1.1 = a ∧ ∃ v, Stores e.1.2 v ∧
      Physical.Advances (config G.matrix s) (baseAt G s) t w u v := by
  intro e
  subst e
  cases act with
  | discover z both =>
    cases both
    · exact ⟨rfl,_,h,z.plain a0⟩
    · let c := config G.matrix s
      let q := c.make t x y (c.pair y)
      have nz : (lowerPlan G.matrix s t k x y true).bud ≠ 0 :=
        ne_of_gt (Names.positive q.bud)
      simp only [revise,branch,Cost.eq,decide_eq_false nz,Bool.false_eq_true,ite_false]
      exact ⟨rfl,_,patch_stores T hs h q (c.mate y),z.insertion.advance a0⟩
  | reuse z found diff => exact ⟨rfl,_,h,Physical.reuse a0 _ _ _ _⟩
  | @insert f g z found arm =>
    let c := config G.matrix s
    let q := c.step t f g
    have nz : (insertPlan G.matrix s t k x y f g).bud ≠ 0 := ne_of_gt (Names.positive q.bud)
    simp only [revise,branch,Cost.eq,decide_eq_false nz,Bool.false_eq_true,ite_false]
    exact ⟨rfl,_,patch_stores T hs h q (f.low.head?.getD g),
      (Physical.arm (bank G.matrix s) z found arm).advance a0⟩

end GMP.Search.Change
