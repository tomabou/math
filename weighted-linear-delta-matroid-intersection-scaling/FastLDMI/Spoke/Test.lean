import FastLDMI.Spoke.Tick
import FastLDMI.Spoke.Quota

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

open Scan.Machine Scan.Machine.Code Tick
variable [DecidableEq K]

abbrev Ask (V K : Type) [Field K] := Context V K × V

def waiting (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K 500 (fun x : Ask V K => decide (x.1.2.waits x.1.1 x.2)) := by
  let p := (left d K (Data V K) (State V K)).first V
  let q := (right d K (Data V K) (State V K)).first V
  let j := right d K (Context V K) V
  let z := q.mode j
  let t := (q.stamp j).pos.negate.conj
    (((z.use (.isKind .pin)).conj ((p.hub j).index j)).disj
      ((z.use (.isKind .full)).conj ((q.tag j).neq j)))
  refine asFunction (cap t ?_) ?_
  · norm_num [Atom.time]
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [State.waits,State.free,State.mode]

abbrev Item (V K : Type) [Field K] := Ask V K × Option (Option V) × Option V

def testOne (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K 2000 (fun x : Item V K =>
      x.1.1.2.consider x.1.1.1 x.1.2 x.2.1 x.2.2) := by
  let p := (left d K (Data V K) (State V K)).first V
  let q := (right d K (Data V K) (State V K)).first V
  let j := right d K (Context V K) V
  let u := (left d K (Option (Option V)) (Option V)).last (Ask V K)
  let v := (right d K (Option (Option V)) (Option V)).last (Ask V K)
  refine cap (consider (p.first _) (q.first _) (j.first _) u v) ?_
  norm_num [Atom.time]

def look (d : Axis V) (D : Data V K) (s : State V K) (i : V) (r : List V) := do
  let z ← run (testOne d K) (((D,s),i),none,none)
  each (fun u j => run (testOne d K) (((D,s),i),u,some j)) z r

def collision (D : Data V K) (s : State V K) (i : V) (r : List V) :=
  r.foldl (fun x j => s.consider D i x (some j)) (s.consider D i none none)

theorem look_ok (d : Axis V) : (look d D s i r).val = collision D s i r ∧
    (look d D s i r).time ≤ 2100*(r.length+1) := by
  refine ⟨by simp [look,each_val,collision],?_⟩
  simp only [look,bind_time]
  refine (Nat.add_le_add (Nat.add_le_add_right (run_le _ _) 1)
    (each_le (n := 2001) (fun _ _ => run_le _ _) _ _)).trans ?_
  omega


end
end FastLDMI.Spoke
