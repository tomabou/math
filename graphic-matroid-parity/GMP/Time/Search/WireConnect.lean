import GMP.Time.Search.WireBeamRun

/-!
# Connecting a fresh sink to the precomputed relay network
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {u v : Pin} {q : Ink} {m : Canopy.Store}

open Cliff

def collect (x : Points) : Run (ZoneEnv × Log) :=
  let r := x.1.1
  let t := x.1.2
  Cost.bind (Cost.frame travel ((r.2,t),x.2,((r.1.2,r.1.1),t.2.2.2))) fun v =>
  ret ((((v.2.1.1.2,v.2.1.1.1),v.1.1),v.1.2),v.2.2)

def connect (z : Points × Batch) : Run Stream :=
  Cost.bind (ends.sweep ((z.1,4),z.2)) fun r =>
  Cost.bind (Cost.frame collect (r.2,r.1)) fun v =>
  Cost.bind (allZones (v.2.2,v.2.1,v.1)) fun o => ret o.2

theorem collect_checked : Checked Bit collect := by certify_cost [travel_checked]
theorem connect_checked : Checked Bit connect := by
  certify_cost [ends.sweep_checked,collect_checked,allZones_checked]

variable {b : Four} (g : Set a N K H m) (w : Owners (K:=K) (H:=H) a N q b)
  (x : ℕ) (y : Pattern)
include g w

theorem collect_spec :
    ∃ s d, collect (env a m x y q,b) = ((env a m x y q,s),d) ∧ a.covers q s.toList ∧
      s.size ≤ 16*(a.height+1) ∧ d ≤ 3549+5200*a.height := by
  obtain ⟨s,d,e,o,v,c⟩ := travel_spec w.agree g.records
  refine ⟨s,d+0+1,?_,o,v,by omega⟩
  simp only [collect,env,letter,Cost.frame,Cost.bind,e,ret]

theorem connect_spec (p : validInk N q) (l : Batch) :
    ∃ b' d s, connect ((env a m x y q,b),l) = ((env a m x y q,b'),d) ∧
      a.covers q s ∧ Added l b' (sink x (a.freshOut q y s)) ∧
      d+b'.size ≤ l.size+1400000*(a.height+1) := by
  obtain ⟨t,f,u,z,r⟩ := (ends_spec g w p x y).paid (w.cover x y) l
  obtain ⟨s,d,e,o,v,c⟩ := collect_spec g w x y
  obtain ⟨b',j,h,y',n⟩ := allZones_spec g p x y o t
  refine ⟨b',f+(d+(j+0+1)+1)+1,s.toList,?_,o,z.join y' ?_,by omega⟩
  · simp only [connect,Cost.bind,Cost.frame,u,e,h,ret]
  intro i j
  simp only [sink,Site.freshOut,or_and_right]
  exact or_comm

end GMP.Search.Wire.Print

