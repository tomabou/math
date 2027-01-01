import FastLDMI.Audit.Price.Leaves
import FastLDMI.Audit.Price.Bounds

/-! # Bounds computed from the ordered leaves of the physical transcript

`distance` is an audit statistic. It is read from the *same* ordered
leaves as the public duration. It is never an input to the solver. -/

open LDMI
namespace FastLDMI.Audit.Price
open Envelope Reduction Reduction.Physical Whole Global Numeric Numeric.Dispatch History CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ} {m i : ℕ}
    {p : Global.Bank m i K} {q : Core n x y K}
open FastLDMI.Audit.Signed (Box)

variable {v : Vouchers} {k : Prices} {s : List (Page p)} {d : ℕ}

theorem roll (s : List (Page p)) :
    variation rawPrices ((s.map sectionOf).flatMap Segment.actions) = displacement s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    rw [List.map_cons,List.flatMap_cons]
    have eq : variation rawPrices
        ((sectionOf j).actions ++ (s.map sectionOf).flatMap Segment.actions) =
        variation rawPrices (itinerary j) +
        variation rawPrices ((s.map sectionOf).flatMap Segment.actions) := by
      rw [variation,List.map_append,List.sum_append]
      rfl
    rw [eq,ih,←(unlabelled j).2.2.2]
    simp only [displacement,List.map_cons,List.sum_cons]

def distance (f : Forest (seat n x y q)) := variation rawPrices (requests f)

theorem distance_eq {f : Forest (seat n x y q)} {s : List (Page q)}
    (e : segments f = s.map sectionOf) :
    distance f = displacement s := by
  rw [distance,actions,e,roll]

def Enclosed (x : Segment p) (B : ℕ) : Prop :=
  Box (rawPrices x.start.raw) (B : ℤ) ∧ Box (rawPrices x.finish.raw) (B : ℤ) ∧
  Seen rawPrices x.actions B ∧ ∀ a ∈ x.actions, Verified (p:=p) a B

theorem enclose (bank : Covered p v k) (e : Checked p W s) (size : p.n ≤ d) :
    ∀ x ∈ s.map sectionOf, Enclosed x (diameter d W (displacement s)) := by
  intro x hx
  obtain ⟨j,f,rfl⟩ := List.mem_map.mp hx
  obtain ⟨u,z,w,_⟩ := e.uniform bank.pos size f
  exact ⟨u,z,w,reply bank e size f⟩

structure Range (f : Forest (seat n x y q)) (d W : ℕ) : Prop where
  bits : diameter d W (distance f) <
    2 ^ (overheadBits d W + Scaling.bits (distance f + 1))
  nodes : ∀ x ∈ segments f, Enclosed x (diameter d W (distance f))
  seen : Seen rawPrices (requests f) (diameter d W (distance f))
  verified : ∀ a ∈ requests f, Verified (p:=q) a (diameter d W (distance f))

theorem range {f : Forest (seat n x y q)} {s : List (Page q)}
    (bank : Covered q v k) (e : Checked q W s) (size : q.n ≤ d)
    (eq : segments f = s.map sectionOf) : Range f d W := by
  have a : ∀ x ∈ segments f, Enclosed x (diameter d W (distance f)) := by
    rw [distance_eq eq,eq]
    exact enclose bank e size
  refine ⟨digits ..,a,?_,?_⟩
  · intro c h
    rw [actions] at h
    obtain ⟨x,hx,u⟩ := List.mem_flatMap.mp h
    exact (a x hx).2.2.1 c u
  intro c h
  rw [actions] at h
  obtain ⟨x,hx,u⟩ := List.mem_flatMap.mp h
  exact (a x hx).2.2.2 c u

end
end FastLDMI.Audit.Price
