import GMP.Policy
open GMP
namespace Examples
def sample : Instance (Fin 6) (Fin 6) where
  edge e :=
    match e.1.val, e.2 with
    | 0, false => (0,1)
    | 0, true => (0,2)
    | 1, false => (0,1)
    | 1, true => (0,3)
    | 2, false => (0,2)
    | 2, true => (0,4)
    | 3, false => (3,0)
    | 3, true => (1,0)
    | 4, false => (1,1)
    | 4, true => (0,4)
    | _, false => (0,4)
    | _, true => (4,0)

def oneGain : Instance (Fin 9) (Fin 3) where
  edge e :=
    match e.1.val, e.2 with
    | 0, false => (0,1)
    | 0, true => (0,2)
    | 1, false => (0,1)
    | 1, true => (0,3)
    | _, false => (0,2)
    | _, true => (0,4)

-- Pair 3 reverses and swaps pair 1. Pair 4 contains a loop.
-- Pair 5 contains two parallel edges. Vertex 5 is isolated.
#guard sample.retained.sort == [0,1,2]
#guard sample.active.sort == [0,1,2,3,4]
#guard (Policy.reference sample).sort == [1,2]

-- On the uncompressed nine-vertex instance, greedy picks pair 0.
-- A gain of length three replaces it by two pairs.
#guard (Driver.Serial.reference oneGain (fun _ => 1)).tables =
  [[⟨1, true⟩, ⟨0, false⟩]]
#guard (Driver.Serial.reference oneGain (fun _ => 2)).tables = [[⟨1, false⟩]]
#guard (Driver.Serial.reference oneGain (fun _ => 1)).answer.sort == [1,2]

-- All four regimes, with the boundary value of the last cap.
#guard Policy.limit 6561 3 == 6562
#guard Policy.limit 65536 5 == 104
#guard Policy.limit 4096 63 == 5
#guard Policy.limit 4096 64 == 1

def empty : Instance (Fin 0) (Fin 0) := ⟨fun e => Fin.elim0 e.1⟩
#guard (Policy.reference empty).card == 0

end Examples
