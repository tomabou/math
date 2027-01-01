import FastLDMI.Scan.Code.Find
import FastLDMI.Scan.Code.Write

/-!
# One step and three passes

There is a uniform linear bound per step. This includes processing
the source, all probes, finding an extremal index and writing the new
state. The implementation pays even for unsuccessful final scans.
-/
open LDMI
namespace FastLDMI.Scan.Machine.Code
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

abbrev Context (V K : Type) [Field K] := Data V K × State V K

set_option maxHeartbeats 1600000 in
def stage (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K (10000 * (d.len+1))
      (fun x : Context V K => x.2.advance x.1 d) := by
  let p := left d K (Data V K) (State V K)
  let q := right d K (Data V K) (State V K)
  let j := right d K (Context V K) V
  let a := p.first V
  let b := q.first V
  let k := right d K (Context V K × V) (Option V)
  let r := resolve (b.first _) (j.first _) k
  let check := option (findCollision a b j) (commit a b j) r
  let active := option (findTrial p q) q check
  let all := option (findWake q) active (wake a b j)
  refine cap (asFunction all ?_) ?_
  · intro x
    dsimp only [State.advance]
    cases State.choose d x.2.starts <;> cases State.choose d (x.2.waits x.1) <;> try rfl
    rename_i i; dsimp only; cases x.2.collision x.1 i d <;> rfl
  · norm_num [Atom.time]
    omega

variable {d : Axis V} {n : ℕ} {f : Data V K → State V K}

def pass (q : Code d K n f) :=
  let u := left d K (Data V K) V
  let v := u.first (State V K)
  let j := right d K (Data V K × V) (State V K)
  let p := (v.pair j).seq (stage d K)
  specify (fun x => (f x).steps x d d.indices) (fold q p) fun _ => rfl

def scan (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Code d K (40000 * (d.len + 1)^2) (fun D : Data V K => output d D) := by
  let p := pass (pass (pass (makeInit d K)))
  refine cap (asFunction p ?_) ?_
  · intro D
    simp only [State.steps,output,List.foldl_append]
  · rw [show 40000 * (d.len+1)^2 = 40000 * d.len^2 + 80000 * d.len + 40000 by ring]
    nlinarith [Nat.zero_le (d.len^2)]

end
end FastLDMI.Scan.Machine.Code
