import GMP.Time.Search.Images

/-!
# Gate generation at an ordinary or immediate discovery

The input index is computed from either of its two consecutive
one-based endpoint identifiers. An immediate tip copies the anchor.
-/

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI Ordered.Input Names
open scoped symmDiff

variable {n m k : ℕ} {x y z : Node n m} {A : PairMatrix Bit n m}
  {s : UMP.Selection m} {t : State (Node n m) Bit}

def growPlan (A : PairMatrix Bit n m) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (x y : Node n m) (both : Bool) : Plan :=
  let c := config A s
  let d := c.make t x y (c.pair y)
  (true,num x,num y,if both then num d.tip else 0,num x)

theorem grows_unchanged (h : Physical.Discovery (config A s) t k x y)
    (loc : (config A s).Local t) (both : Bool) (hz : t.labeled z = true) :
    ((config A s).discover t k x y both).path z = t.path z := by
  let c := config A s
  let d := c.make t x y (c.pair y)
  obtain ⟨a,b⟩ := h.line.away (.inl hz)
  have old : d.old z := h.space.old (.inl hz)
  have miss : (t.path z).any d.inside = false := by
    apply List.any_eq_false.mpr
    intro v hv
    have active := (loc.paths _ hz _ hv).symm
    have before : d.old v := h.space.old active
    obtain ⟨u,w⟩ := h.line.away active
    rw [Config.make_old before]
    simp [Config.pair,u,w,c]
  cases both
  · simp [Config.discover,Config.lower,Config.prepare,b]
  · change (if z = c.mate y then _ else if z = y ∧ (some d.tip).isSome then _
      else (c.prepare t x y).liftPath d z) = _
    simp [State.liftPath,Config.prepare,old.2,miss,a,b,c]

theorem input_leaf (i : Fin m) (b : Bool) :
    (num (n := n) (.inl (i,b)) + 1)/2 = i.val+1 := by
  cases b <;> simp [num,Tree.inputId] <;> omega

theorem Diagram.discover (h : Physical.Discovery (config A s) t k x y)
    (loc : (config A s).Local t) (both : Bool) :
    Diagram t ((config A s).discover t k x y both) (growPlan A s t x y both) := by
  obtain ⟨_,slot⟩ := h.slot
  have lx : t.labeled x = true := (h.core.ord.slots _ _ _ slot).1
  refine ⟨?_,fun z hz => congrArg project (grows_unchanged h loc both hz),?_⟩
  · intro z hz
    cases both <;> simp [Config.discover,Config.instant,Config.lower,State.join,
      State.pivot,Config.prepare,hz]
  intro z hz lab
  rcases y with ⟨i,b⟩|r
  case inr => cases h.real
  let y : Node n m := .inl (i,b)
  let c := config A s
  let d := c.make t x y (c.pair y)
  have first : num y = num (n := n) (.inl (i,b)) := rfl
  have pair : c.mate y ≠ y := by cases b <;> simp [c,y,config,Reverse.setup]
  have no : d.tip ≠ y := by simp [d,c,y,Config.make,config,Reverse.setup]
  have none : d.tip ≠ c.mate y := by cases b <;> simp [d,c,y,Config.make,config,Reverse.setup]
  have eq : project [d.bud,d.tip] = ∅ := project_make A s t x y (c.pair y)
  have left : project [y,c.mate y] = {i} := project_pair A s i b
  have right : project [c.mate y,y] = {i} := project_pair' A s i b
  change Paths.Uses (labels t) (value t)
    ((growPlan A s t x y both).command (num z) (num (t.parent z))) z
    (value (c.discover t k x y both) z)
  cases both
  · have new : z = c.mate y := by
      simpa [Config.discover,Config.lower,Config.prepare,hz] using lab
    have out : value (c.discover t k x y false) z = value t x ∆ {i} := by
      simp only [value,Config.discover,Config.lower,Bool.false_eq_true,ite_false,ite_eq_left new,project_append,left]
    rw [out]
    simp only [growPlan,Plan.command,Plan.grow,Plan.first,Plan.second,Plan.tip,
      Bool.false_eq_true,ite_false,ite_true,(positive z).ne',first,input_leaf]
    exact Paths.Uses.pair (mem_labels.mpr lx) _
  · have new : z = d.tip ∨ z = c.mate y ∨ z = y := by
      simpa [Config.discover,Config.instant,Config.lower,State.pivot,State.join,Config.prepare,
        hz,or_assoc,d,c,y] using lab
    by_cases tip : z = d.tip
    · have out : value (c.discover t k x y true) z = value t x := by
        subst z
        simp only [value,Config.discover,Config.instant,State.join,Config.lower,ite_true]
        change project (if d.tip = c.mate y then _ else if d.tip = y ∧ _ then _
          else (c.prepare t x y).liftPath d d.tip) = _
        simp [State.liftPath,Config.prepare,no,none,eq]
        rfl
      rw [out]
      have name : num z = (growPlan A s t x y true).tip := congrArg num tip
      rw [Plan.command,ite_eq_left name]
      exact Paths.Uses.copy (mem_labels.mpr lx)
    · have out : value (c.discover t k x y true) z = value t x ∆ {i} := by
        rcases new.resolve_left tip with a|a
        · change project (if z = c.mate y then t.path x ++ [d.bud,d.tip] ++ [y,c.mate y]
            else _) = _
          rw [ite_eq_left a,project_append,project_append,eq,empty_right,left]
          rfl
        · change project (if z = c.mate y then _ else if z = y ∧ (some d.tip).isSome then
            t.path x ++ [d.bud,d.tip] ++ [c.mate y,y] else _) = _
          rw [ite_eq_right (a.symm ▸ pair.symm),ite_eq_left ⟨a,rfl⟩,
            project_append,project_append,eq,empty_right,right]
          rfl
      have diff : num z ≠ (growPlan A s t x y true).tip :=
        fun e => tip (Names.injective e)
      rw [out,Plan.command,ite_eq_right diff]
      change Paths.Uses _ _ (Cmd.pair (num z) (num x) ((num y+1)/2)) _ _
      rw [first,input_leaf]
      exact Paths.Uses.pair (mem_labels.mpr lx) _

end GMP.Search.Routes

