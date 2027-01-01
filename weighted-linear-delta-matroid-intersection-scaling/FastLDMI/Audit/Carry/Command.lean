import FastLDMI.Audit.Carry.Policies

/-! # The physical command interpreter preserves the cache predicate -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.Carry
open Global Global.Action Numeric Numeric.Entry CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 250000

variable {K : Type} [Field K] [DecidableEq K] {m i : ℕ} {p : Bank m i K}
  {G : Cargo (Tips m i) (Fin i) K → Prop}
  {r : Raw.Page m i K} (w : Policies G p.high)

open Numeric.Machine

include w in
theorem effect (B : HeapTree (Entry.Code.width m i) m) (q : Request (Tips m i) (Fin m))
    (s : Safe G r) : After (Global.command p B r q) (Safe G) := by
  cases q with
  | reset =>
    apply continuation; intro z
    apply continuation; intro x
    apply either
    · apply continuation; intro y
      apply continuation; intro Z
      apply returns; intro g t h
      apply computed
      exact present (e:=((g.1,Z),g.2)) rfl (w.boot _ _ _ h)
    · exact computed s
  | watch =>
    apply decoded; intro e _
    apply returns; intro g t h
    apply computed
    exact present (e:=g.2) rfl (w.watch _ _ _ _ h)
  | batch =>
    apply decoded; intro e d
    apply returns; intro g t h
    apply computed
    exact present (e:=g.2) rfl (w.batch _ _ _ _ (s e d) h)
  | maximum | consume | prepare | sizes | width =>
    apply continuation; intro x
    exact computed s
  | release =>
    apply decoded; intro z _
    apply either
    · exact computed (absent rfl)
    · apply continuation; intro x
      exact computed (absent rfl)
  | «raise» =>
    apply either
    · apply continuation; intro j
      exact computed s
    · apply decoded; intro z _
      apply either
      · apply decoded; intro e d
        apply continuation; intro j
        apply computed
        exact present (e:=((j.2,e.1.2),(p.high.update r.mem.active j.1.1 e.2).val))
          rfl (w.refresh _ _ _ (s e d))
      · apply continuation; intro j
        exact computed s
  | align => exact computed s

include w in
theorem installed (B : HeapTree (Entry.Code.width m i) m) (q : Request (Tips m i) (Fin m))
    (s : Safe G r) : After (Global.execute p B r q) (Safe G) := by
  rintro y k ⟨x,_,_,⟨rfl,_⟩,q',_⟩
  exact effect w B q s q'


end
end FastLDMI.Audit.Carry
