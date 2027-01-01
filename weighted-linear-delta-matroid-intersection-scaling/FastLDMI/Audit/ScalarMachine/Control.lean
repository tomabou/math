import FastLDMI.Audit.ScalarMachine.Template
import FastLDMI.Numeric.Code.Cost
import FastLDMI.Numeric.Code.Bands

namespace FastLDMI.Audit.ScalarMachine

open Numeric Numeric.Machine Steps Steps.Evaluation

set_option maxHeartbeats 3500000
set_option maxRecDepth 2500

def assign (t m : ℕ) (i : ℕ) := if i = 0 then t else m

/-- The two identifiers 0 and 1 in numerical templates stand for terminal
and tree capacity. The expansion reduces only fixed program constructors. -/
local macro "expand_controller" : tactic =>
  `(tactic| (
    rw [program_plug]
    dsimp only [program,compile,
      Prog.makeZone,Prog.classify,Prog.doubling,Prog.increments,
      Prog.selection,Prog.selected,Prog.choose,Prog.majority,Prog.sideScore,Prog.candidates,
      Prog.small,Prog.equal,Prog.rich,Prog.rule,Prog.excess,Prog.score,Prog.normalization,
      Prog.normalize,Prog.pruneAll,Prog.prune,Prog.suppress,Prog.concentrate,Prog.opposite,
      Prog.collapseAll,Prog.collapse,Prog.contract,Prog.redirect,Prog.ceilings,Prog.limits,
      Prog.limit,Prog.push,Prog.move,Prog.shorten,Prog.prices,Prog.unitStep,Prog.units,
      Prog.count,Prog.number,Prog.degree,Prog.incident,Prog.touches,Prog.seek,Prog.erase,
      Prog.filter,Prog.card,Prog.pop,Prog.sumOn,Prog.sum,
      Prog.cast,Prog.atom,Prog.copy,Prog.left,Prog.right,Prog.pair,Prog.seq,Prog.bind,
      Prog.lift,Prog.fst,Prog.snd,Prog.branch,Prog.option,Prog.table,Prog.mask,
      Prog.forward,Prog.backward,Prog.tree,Prog.low,Prog.flag,Prog.tag,Prog.read,Prog.member,
      Prog.eq,Prog.plus,Prog.minus,Prog.times,Prog.le,Prog.lt,Prog.both,Prog.either,
      Prog.neg,Prog.xor,Prog.some,Prog.none,Prog.verts,Prog.edges,Prog.src,Prog.dst,
      Prog.shade,Prog.side,Prog.pos,Prog.len]
    simp only [erase,erase_asFunction]
    rfl))

theorem count_layout (t : ℕ) :
    (program id (Prog.count 0)).plug (fun _ => t) = program id (Prog.count t) := by
  expand_controller

theorem zone_layout (n : ℕ) :
    (program id (Prog.makeZone 0)).plug (fun _ => n) = program id (Prog.makeZone n) := by
  expand_controller

theorem unit_layout (m : ℕ) :
    (program id (Prog.unitStep 0)).plug (fun _ => m) = program id (Prog.unitStep m) := by
  expand_controller

theorem move_layout (t m : ℕ) :
    (program id (Prog.move 0 1)).plug (assign t m) =
      program id (Prog.move t m) := by
  expand_controller

theorem ceilings_layout (t m : ℕ) :
    (program id (Prog.ceilings 0 1)).plug (assign t m) =
      program id (Prog.ceilings t m) := by
  expand_controller

theorem selection_layout (t m : ℕ) :
    (program id (Prog.selection 0 1)).plug (assign t m) =
      program id (Prog.selection t m) := by
  expand_controller

theorem normalization_layout (t m : ℕ) :
    (program id (Prog.normalization 0 1)).plug (assign t m) =
      program id (Prog.normalization t m) := by
  expand_controller

end FastLDMI.Audit.ScalarMachine
