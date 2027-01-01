import FastLDMI.Audit.Carry.Command

/-! # Each numerical instruction uses the previous physical output -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.Carry
open Global Global.Action Numeric Numeric.Entry CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 250000

variable {K : Type} [Field K] [DecidableEq K] {m i : ℕ} {p : Bank m i K}
  {G : Cargo (Tips m i) (Fin i) K → Prop} {h : 0 < m}
open Numeric.Dispatch

theorem mounts {z : Launch m i K} (d : Paid (Raw.storage h p).mount z) :
    Safe G d.result := by
  refine absent ?_
  have e : Action.calcOn
    (Global.boot (Tier.Emit.ordinal m) p.cfg (Global.terminal h i) z) d.result d.ticks := d.run
  rw [e.1]
  rfl

def Pair (G : Cargo (Tips m i) (Fin i) K → Prop) (c : Command (Raw.machine p)) :=
  Safe G c.source.raw ∧ Safe G c.result

variable (w : Policies G p.high)
include w

theorem replay {x y : ChartNode m i (Raw.Page m i K)}
    {l : List (Command (Raw.machine p))} (a : Replay (Raw.machine p) x l y)
    (s : Safe G x.raw) : Safe G y.raw ∧ ∀ c ∈ l, Pair G c := by
  induction a with
  | empty => exact ⟨s,by simp⟩
  | step c t ih =>
    have e : Safe G c.result := installed w c.source.tree c.request s c.run
    obtain ⟨u,v⟩ := ih e
    refine ⟨u,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|m
    · exact ⟨s,e⟩
    · exact v _ m

variable {src : Source m i K (Raw.Page m i K)}

theorem follows (d : Child (Raw.storage h p) (Raw.machine p) h src) :
    Safe G d.last.raw ∧ ∀ c ∈ commands d.numerical, Pair G c :=
  replay w d.commands_replay (mounts d.start.mounted)

theorem answer {u : Reply m i (Raw.Page m i K)} {k : ℕ}
    (e : invocation (Raw.storage h p) (Raw.machine p) h src u k) : Safe G u.2.raw := by
  obtain ⟨d,rfl,_⟩ := invocation_iff.mp e
  rw [d.reply_eq]
  exact (follows w d).1

theorem items (d : Child (Raw.storage h p) (Raw.machine p) h src) :
    ∀ c ∈ d.numerical, Good G (Console.interface (h:=h) (p:=p) (.engine c)) := by
  intro c e
  cases c with
  | instruction => trivial
  | command c =>
    exact (follows w d).2 c (List.mem_filterMap.mpr ⟨.command c,e,rfl⟩)


end
end FastLDMI.Audit.Carry
