import FastLDMI.Audit.Carry.Replay

/-! # Mount, numerical calls and the retained page of a digit receipt -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.Carry
open Global Global.Action Numeric Numeric.Entry CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 250000

variable {K : Type} [Field K] [DecidableEq K] {m i : ℕ} {p : Bank m i K}
  {G : Cargo (Tips m i) (Fin i) K → Prop} {h : 0 < m}

def Accept (G : Cargo (Tips m i) (Fin i) K → Prop) :
    Source m i K (Raw.Page m i K) → Prop
  | .first _ => True
  | .next x => Safe G x.2.2.raw

variable {src : Source m i K (Raw.Page m i K)}

theorem before (d : Material (Raw.storage h p) h src) (z : Accept G src) :
    ∀ c ∈ d.before, Good G (Console.interface (h:=h) (p:=p) (.entry c)) := by
  cases d with
  | first => simp [Material.before]
  | next x f y =>
    change Safe G x.2.2.raw at z
    intro c m
    simp only [Material.before,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact True.intro | exact z

theorem start (d : Material (Raw.storage h p) h src) (z : Accept G src) :
    ∀ c ∈ d.log, Good G (Console.interface (h:=h) (p:=p) (.entry c)) := by
  intro c mem
  simp only [Material.log,List.mem_append] at mem
  rcases mem with ((u|u)|u)|u
  · exact before d z c u
  · obtain rfl := List.mem_singleton.mp u
    exact True.intro
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp u
    exact True.intro
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact True.intro | exact mounts d.mounted

theorem leaves (w : Policies G p.high)
    (d : Child (Raw.storage h p) (Raw.machine p) h src) (z : Accept G src) :
    ∀ c ∈ d.log, Good G (Console.interface (h:=h) (p:=p) c) := by
  intro c mem
  simp only [Child.log,List.mem_append] at mem
  rcases mem with (((u|u)|u)|u)|u
  · obtain ⟨a,e,rfl⟩ := List.mem_map.mp u
    exact start d.start z a e
  · obtain rfl := List.mem_singleton.mp u
    exact True.intro
  · obtain ⟨a,e,rfl⟩ := List.mem_map.mp u
    exact items w d a e
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact True.intro | exact (follows w d).1
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp u
    exact True.intro


end
end FastLDMI.Audit.Carry
