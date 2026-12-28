import GMP.Time.Search.WireVolume

/-!
# The entire static gate table for one newly created history row
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

def put (z : Request × Batch) :=
  Cost.bind (core.write (((z.1,z.1.1.2.1.1),2),z.2)) fun x =>
  Cost.bind (pairs.write (((x.1,x.1.1.2.1.1),2),x.2)) fun y =>
    poles.write (((y.1,y.1.1.2.1.1),y.1.1.1.2.2.1),y.2)

theorem put_checked : Checked Bit put := by
  unfold put
  certify_cost [core.write_checked,pairs.write_checked,poles.write_checked]

theorem static_iff : a.Static i u v ↔
    (Lifts a i u v ∨ Matches a i u v) ∨ Spans a i u v := by
  constructor
  · intro h
    cases h with
    | link x y => exact .inl (.inl (.link x y))
    | rise x y z => exact .inl (.inl (.rise x y z))
    | select x y z t w => exact .inl (.inr (.select x y z t w))
    | one x y z t => exact .inr (.one x y z t)
    | low x y z => exact .inr (.low x y z)
    | high x y z => exact .inr (.high x y z)
  rintro ((h|h)|h)
  · cases h with
    | link x y => exact .link x y
    | rise x y z => exact .rise x y z
  · cases h with
    | select x y z t w => exact .select x y z t w
  cases h with
  | one x y z t => exact .one x y z t
  | low x y z => exact .low x y z
  | high x y z => exact .high x y z

def fee (b h : ℕ) := 400000000000*(b + b^5 + h*b^4 + 1)

theorem put_spec (g : Given a N K H i m) (x : Batch) :
    ∃ y d, put (request a m i,x) = ((request a m i,y),d) ∧
      Added x y (a.Static i) ∧ d + y.size ≤ x.size + fee a.base a.height := by
  obtain ⟨u,d,z,w,c⟩ := (core_spec g).paid x
  obtain ⟨v,e,r,o,f⟩ := (pairs_spec g).paid u
  obtain ⟨y,t,s,h,b⟩ := (poles_spec g).paid v
  refine ⟨y,d+(e+t+1)+1,?_,?_,?_⟩
  · have ht : m.2.1 = a.height := g.records.powers.height
    have key : (request a m i).1.2.1.1 = a.base := rfl
    have dep : (request a m i).1.1.2.2.1 = a.height := ht
    simp only [put,key,dep,z,r,s,Cost.bind]
  · have l := w.join (R:=fun u v => Lifts a i u v ∨ Matches a i u v) o (fun _ _ => Iff.rfl)
    exact l.join h (fun _ _ => static_iff)
  have p := core_price a.base
  have q := pairs_price a.base
  have r := poles_price a.base a.height
  unfold fee
  omega

end GMP.Search.Wire.Print

