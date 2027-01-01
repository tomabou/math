import FastLDMI.TrailWorker.Split

/-! Structural recursion with the actual first child root passed as the second child's starting index. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

def parse (h : ZeroOracle z) (C : Dag.Board I K) (A : Finset I) (φ : I → I) :
    Script I K → I → ℕ → Evaluation (Cull.Record I K)
  | .say e,j,_ => scalar h e j
  | .lift _ _ (.say e),j,n => lifted e j n
  | .fork (.add k (.lift _ _ p)) q,j,n =>
    let v := prefixFork A k p q
    let i := v.value.2.1
    if v.value.1 then
      match q with
      | .lift _ x r =>
        let b := split z C φ i j n x r
        let t := b.value.2.2
        let y := parse h C A φ v.value.2.2.1 t.start t.first
        let a := load y.value.1
        let w := parse h C A φ r a.value t.second
        let o := node t.style t.order b.value.1 y.value w.value
        ⟨o.value,v.events ++ b.events ++ jump.events ++ y.events ++ a.events ++
          jump.events ++ w.events ++ o.events⟩
      | _ =>
        let f := rejectFork q j n
        ⟨f.value,v.events ++ f.events⟩
    else
      let a := pass j n
      let y := parse h C A φ v.value.2.2.2 a.value.1 a.value.2
      let o := wrapTap i y.value
      ⟨o.value,v.events ++ a.events ++ y.events ++ o.events⟩
  | s,j,_ => reject s j
termination_by structural s _ _ => s

end
end FastLDMI.TrailWorker

/-! Exact overhead at an inactive fork. A malformed active fork enters bounded recovery instead. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}

omit [Field K] in
theorem unary (k : I) (p q : Script I K) (A : Finset I) (j : I) (n : ℕ)
    (x : Evaluation (Cull.Record I K)) :
    (prefixFork A k p q).events.length + (pass j n).events.length +
      x.events.length + (wrapTap k x.value).events.length = x.events.length + tapCost := by
  change 12+3+x.events.length+5 = x.events.length+20
  omega

theorem inactive [DecidableEq K] (h : ZeroOracle z) (C : Dag.Board I K) (A : Finset I)
    (φ : I → I) (k : I) (s : Finset I) (x : Symbol I K) (p q : Script I K)
    (j : I) (n : ℕ) (d : k ∉ A)
    (g : measure (parse h C A φ q j n) = Cull.parse (symbols C) A φ q j n) :
    measure (parse h C A φ (.fork (.add k (.lift s x p)) q) j n) =
      Cull.parse (symbols C) A φ (.fork (.add k (.lift s x p)) q) j n := by
  have b (q : Script I K) : ¬ (prefixFork A k p q).value.1 = true :=
    mt decide_eq_true_iff.mp d
  cases q <;> rw [parse,Cull.parse,if_neg (b _),if_neg d,← g]
  all_goals try solve | intro _ _ _ u; contradiction
  all_goals
    apply measure_eq
    refine ⟨rfl,?_⟩
    dsimp only
    rw [List.length_append,List.length_append,List.length_append]
    exact unary k p _ A j n _

theorem malformed [DecidableEq K] (h : ZeroOracle z) (C : Dag.Board I K) (A : Finset I)
    (φ : I → I) (k : I) (s : Finset I) (x : Symbol I K) (p q : Script I K)
    (j : I) (n : ℕ) (d : k ∈ A)
    (u : ∀ (a : Finset I) (w : Symbol I K) (r : Script I K), q = .lift a w r → False) :
    measure (parse h C A φ (.fork (.add k (.lift s x p)) q) j n) =
      Cull.parse (symbols C) A φ (.fork (.add k (.lift s x p)) q) j n := by
  have b : (prefixFork A k p q).value.1 = true := decide_eq_true d
  rw [parse.eq_4 _ _ _ _ _ _ _ _ _ _ _ u,Cull.parse.eq_4 _ _ _ _ _ _ _ _ _ _ u,
    if_pos b,if_pos d]
  apply measure_eq
  refine ⟨(rejectFork_exact q j n).1,?_⟩
  dsimp only
  rw [List.length_append,(prefix_exact ..).2,(rejectFork_exact ..).2]
  rfl

end
end FastLDMI.TrailWorker

/-! The active fork contributes exactly forty operations outside both recursive calls. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}
variable [DecidableEq K]

theorem active_pair (h : ZeroOracle z) (C : Dag.Board I K) (A : Finset I)
    (φ : I → I) (k : I) (s : Finset I) (x : Symbol I K) (p : Script I K)
    (j : I) (n : ℕ) (d : k ∈ A) (u : Finset I) (y : Symbol I K) (r : Script I K)
    (l : let t := direction C φ k j n y
         measure (parse h C A φ p t.start t.first) =
           Cull.parse (symbols C) A φ p t.start t.first)
    (g : let t := direction C φ k j n y
         let a := Cull.parse (symbols C) A φ p t.start t.first
         measure (parse h C A φ r a.result.1 t.second) =
           Cull.parse (symbols C) A φ r a.result.1 t.second) :
    measure (parse h C A φ (.fork (.add k (.lift s x p)) (.lift u y r)) j n) =
      Cull.parse (symbols C) A φ (.fork (.add k (.lift s x p)) (.lift u y r)) j n := by
  have b : (prefixFork A k p (.lift u y r)).value.1 = true := decide_eq_true d
  rw [parse.eq_3,Cull.parse.eq_3,if_pos b,if_pos d]
  dsimp only [direction] at l g
  dsimp only
  rw [← g,← l]
  apply measure_eq
  simp only [Evaluation.Emits,List.length_append,(prefix_exact ..).1,
    (prefix_exact ..).2,(split_exact h ..).1,(split_exact h ..).2,direction,
    TrailSteps.measure,jump,TrailSteps.load,List.length_cons,List.length_nil]
  refine ⟨rfl,?_⟩
  have f (w : Style K) (e : Bool) (i : I) (v a : Cull.Record I K) :
      (node w e i v a).events.length = 6 := rfl
  rw [f]
  change _ = _ + 40
  omega

end
end FastLDMI.TrailWorker

/-! The parser recovers both parts of the record and the original elapsed count on arbitrary scripts. -/

namespace FastLDMI.TrailWorker
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}
variable [DecidableEq K]

theorem parse_eq (h : ZeroOracle z) (C : Dag.Board I K) (A : Finset I) (φ : I → I)
    (p : Script I K) (j : I) (n : ℕ) :
    measure (parse h C A φ p j n) = Cull.parse (symbols C) A φ p j n := by
  refine Cull.parse.induct (symbols C) A φ
    (fun s i m => measure (parse h C A φ s i m) = Cull.parse (symbols C) A φ s i m)
    ?_ ?_ ?_ ?_ ?_ ?_ p j n
  · intro e i m
    rw [parse,Cull.parse]
    apply measure_eq
    exact scalar_exact h e i
  · intro t x e i m
    rw [parse,Cull.parse]
    apply measure_eq
    exact lifted_exact e i m
  · exact active_pair h C A φ
  · exact malformed h C A φ
  · exact inactive h C A φ
  intro s i m a b c
  rw [parse.eq_5 h C A φ s i m a b c,Cull.parse.eq_5 _ _ _ _ _ _ a b c]
  apply measure_eq
  exact reject_exact s i

end
end FastLDMI.TrailWorker
