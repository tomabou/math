import GMP.Time.Search.Publish

/-!
# The lower label roll

Ordinary discovery emits only the mate. Immediate discovery emits
the mate, the upper endpoint and a copy of the anchor for the new
tip. Only the first of these vertices receives a search position.
-/

namespace GMP.Search.Roll.Lower

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Routes

variable {n m k : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {c : Config (Node n m)} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}

def labels (c : Config (Node n m)) (t : State (Node n m) Bit) (x y : Node n m) (both : Bool) :=
  if both then [c.mate y,y,(c.make t x y (c.pair y)).tip] else [c.mate y]

def live (c : Config (Node n m)) (y z : Node n m) := decide (z = c.mate y)

theorem distinct (h : Physical.Discovery c t k x y) :
    (c.make t x y (c.pair y)).tip ≠ y ∧
      (c.make t x y (c.pair y)).tip ≠ c.mate y := by
  have nil : c.real (c.make t x y (c.pair y)).tip = false := h.space.dummy _
  exact ⟨fun eq => Bool.noConfusion (nil.symm.trans (eq.symm ▸ h.real)),
    fun eq => Bool.noConfusion (nil.symm.trans (eq.symm ▸ h.mate))⟩

theorem mate_ne (h : Physical.Discovery (config A s) t k x y) : (config A s).mate y ≠ y := by
  rcases y with ⟨i,b⟩|r
  · cases b <;> simp [config,Reverse.setup]
  cases h.real

theorem roster (h : Physical.Discovery c t k x y) (ne : c.mate y ≠ y) (both : Bool) :
    Roster c t (c.discover t k x y both) (labels c t x y both) (live c y) := by
  obtain ⟨ny,nm⟩ := distinct h
  have off := (h.line.fresh _ (.inl rfl)).2
  have mate : t.labeled (c.mate y) = false := (h.line.fresh _ (.inr rfl)).2
  have tip : t.labeled (c.make t x y (c.pair y)).tip = false := h.space.spare _
  constructor
  · cases both <;> simp [labels,ne,Ne.symm ny,Ne.symm nm]
  · intro z
    cases both
    · simp only [labels,Config.discover,Config.lower,Config.prepare,Bool.false_eq_true,ite_false,
        Option.isSome_none,Bool.and_false,Bool.or_false,List.mem_singleton,Bool.or_eq_true,beq_iff_eq]
      grind only
    simp only [labels,Config.discover,Config.instant,State.join,Config.lower,State.pivot,Config.prepare,
      ite_true,Option.isSome_some,Bool.and_true,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false]
    grind only
  · have active : (labels c t x y both).filter (live c y) = [c.mate y] := by
      cases both <;> simp [labels,live,Ne.symm ne,nm]
    rw [active]
    cases both <;> rfl

theorem heights (h : Physical.Discovery c t k x y) (ne : c.mate y ≠ y) :
    c.height (c.discover t k x y false) (c.mate y) = k+1 ∧
    c.height (c.discover t k x y true) (c.mate y) = k+1 ∧
    c.height (c.discover t k x y true) y = k+1 ∧
    c.height (c.discover t k x y true) (c.make t x y (c.pair y)).tip = k := by
  obtain ⟨i,slot⟩ := h.slot
  obtain ⟨lx,hx⟩ := h.core.ord.slots _ _ _ slot
  have stem : Path.At c.real (t.path x) k := hx ▸ h.core.mass _ lx
  let d := c.make t x y (c.pair y)
  have same : Path.At c.real (t.path x ++ [d.bud,d.tip]) k :=
    stem.tip (h.space.dummy _) (h.space.dummy _)
  obtain ⟨ny,nm⟩ := distinct h
  refine ⟨?_,?_,?_,?_⟩
  · simpa [Config.height,Config.discover,Config.lower] using (stem.lower h.real h.mate).level
  · simpa [Config.height,Config.discover,Config.instant,State.join,Config.lower,d]
      using (same.lower h.real h.mate).level
  · simpa [Config.height,Config.discover,Config.instant,State.join,Config.lower,d,Ne.symm ne]
      using (same.lower h.mate h.real).level
  · simpa [Config.height,Config.discover,Config.instant,State.join,Config.lower,d,nm,ny,
      State.pivot,State.liftPath,Config.prepare,show (c.make t x y (c.pair y)).c = x by rfl]
      using same.level

end GMP.Search.Roll.Lower
