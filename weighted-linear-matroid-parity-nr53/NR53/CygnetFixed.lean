import NR53.LaneState

/-! Both the initial explicit transfer table and subsequent sparse price clocks use the same scalar interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front
variable {F X : Type} [Field F] [DecidableEq F]
  {c : X → Reserve.Config F} {p : X → Mem (Pile F)} {t i : X → ℕ}

section

abbrev TransferPrice := Bool × (ℕ × Mem ℤ × Mem ℤ) × Mem Bool

def directPrice (v : Mem ℤ) : TransferPrice :=
  (false,(0,v,v),fun _ => false)

def localPrice (c : Reserve.Config F) (v : TransferPrice) (i : ℕ) :=
  let k := stageKey c i
  let p := v.2.1
  p.2.2 i + (if i = k then p.2.1 k else 0-p.2.1 k) + (p.1:ℤ)*rateAt c.1 i

def localShift (c : Reserve.Config F) (v : TransferPrice) (p : Mem (Pile F)) (i : ℕ) :=
  let k := stageKey c i
  let enabled := decide (i < c.2.2.1) && v.2.2 k &&
    decide (localPrice c v k = localPrice c v i)
  (k,if enabled then (Pile.top (p i)).2.2.1 else 0)

def transferCell (c : Reserve.Config F) (v : TransferPrice) (p : Mem (Pile F)) (t i : ℕ) :=
  if v.1 then localShift c v p i else shiftCell c v.2.1.2.2 p t i

variable {v : X → TransferPrice}

theorem fixed_localPrice (u : Fixed F c) (r : Fixed F v) (h : Fixed F i) :
    Fixed F (fun x => localPrice (c x) (v x) (i x)) := by
  have k := fixed_stageKey u h
  have p := r.snd.fst
  have z := p.snd.fst.get k
  exact ((p.snd.snd.get h).plus (.by_test (h.eq k) z ((Fixed.int 0).minus z))).plus
    (p.fst.scale (rate_cost u.fst h))

end

/-! The lookup for a normalization step counts both price comparisons, the opening flag, and the coefficient at the stack top. -/
section
variable {v : X → TransferPrice}

theorem fixed_localShift (u : Fixed F c) (r : Fixed F v) (g : Fixed F p) (h : Fixed F i) :
    Fixed F (fun x => localShift (c x) (v x) (p x) (i x)) := by
  have k := fixed_stageKey u h
  have z := (fixed_localPrice u r k).sameInt (fixed_localPrice u r h)
  have e := ((h.lt u.snd.snd.fst).both (r.snd.snd.get k)).both z
  exact k.pair (e.branch (top_cost (g.get h)).snd.snd.fst (.lit 0))

theorem fixed_transferCell (u : Fixed F c) (r : Fixed F v) (g : Fixed F p)
    (l : Fixed F t) (h : Fixed F i) :
    Fixed F (fun x => transferCell (c x) (v x) (p x) (t x) (i x)) :=
  r.fst.branch (fixed_localShift u r g h) (fixed_shiftCell u r.snd.fst.snd.snd g l h)

end

end NR53.Reserve.Splice
