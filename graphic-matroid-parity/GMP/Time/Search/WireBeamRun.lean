import GMP.Time.Search.WirePoints
import GMP.Time.Search.Each

/-!
# Reading the compressed traversal log once
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

open Cliff

abbrev Stream := ZoneEnv × Batch

def recover (z : Zone × Stream) : Run Stream :=
  Cost.bind (zones.sweep (((z.2.1,z.1),5),z.2.2)) fun r =>
  ret (r.1.1,r.2)

def allZones := Each.run recover (false,0,0)

theorem recover_checked : Checked Bit recover := by certify_cost [zones.sweep_checked]

theorem allZones_checked : Checked Bit allZones :=
  Each.checked (.pair .bit (.pair .index .index)) recover_checked _

variable (g : Set a N K H m) (p : validInk N q) (x : ℕ) (y : Pattern)
include g p

theorem recover_spec {z : Zone} (u : a.readsZone q z) (l : Batch) :
    ∃ b d, recover (z,env a m x y q,l) = ((env a m x y q,b),d) ∧
      Added l b (sink x (a.openOut q y z)) ∧ d+b.size ≤ l.size+82908 := by
  obtain ⟨b,d,e,h,c⟩ := (zone_spec g u p x y).paid (chosen_iff u x y) l
  refine ⟨b,d+0+1,?_,h,by omega⟩
  simp only [recover,Cost.bind,e,ret]

theorem recover_many (s : List Zone) (u : ∀ z ∈ s, a.readsZone q z) (l : Batch) :
    ∃ b d, Each.applyAll recover s (env a m x y q,l) = ((env a m x y q,b),d) ∧
      Added l b (sink x (a.beams q y s)) ∧ d+b.size ≤ l.size+82909*s.length := by
  induction s generalizing l with
  | nil =>
    refine ⟨l,0,rfl,⟨[],by simp,?_,?_⟩,by simp⟩
    · simp
    simp [sink,Site.beams]
  | cons z s ih =>
    obtain ⟨b,d,e,h,c⟩ := recover_spec g p x y (u z List.mem_cons_self) l
    obtain ⟨v,r,w,t,f⟩ := ih (fun j m => u _ (List.mem_cons_of_mem _ m)) b
    refine ⟨v,d+r+1,?_,h.join t ?_,by rw [List.length_cons]; omega⟩
    · simp only [Each.applyAll,e,w,Cost.bind]
    intro u v
    simp only [sink,Site.beams,List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem allZones_spec {s : Log} (u : a.covers q s.toList) (l : Batch) :
    ∃ b d, allZones (s,env a m x y q,l) = ((s,env a m x y q,b),d) ∧
      Added l b (sink x (a.beams q y s.toList)) ∧ d+b.size ≤ l.size+4+82912*s.size := by
  obtain ⟨b,d,e,h,c⟩ := recover_many g p x y s.toList u.valid l
  rw [Array.length_toList] at c
  refine ⟨b,d+4+3*s.size,?_,h,by omega⟩
  rw [allZones,Each.run_eq,e]

end GMP.Search.Wire.Print

