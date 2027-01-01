import FastLDMI.Material.Evaluate

/-!
# A simultaneous group of fan updates

No read within a group may depend on another update of the same
group. Such a group can be serialized in any order. This permits
arbitrary recursive splits of the physical stream.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

def general (b : Fin n) (r : Fin n → K) : Gate K n := ⟨b,r,fun _ => false,true⟩

def pass (q : Fin k → Fin n) (R : Rect K k n) (xs : List (Fin k)) : List (Event K n) :=
  xs.map fun i => .fan (general (q i) (R i))

def group (q : Fin k → Fin n) (R : Rect K k n) := pass q R (List.finRange k)

def combine (q : Fin k → Fin n) (R : Rect K k n) : List (Fin k) → Sq K n
  | [] => 1
  | i::xs => fork (q i) (R i) * combine q R xs

def spread (q : Fin k → Fin n) (R : Rect K k n) := combine q R (List.finRange k)

def Parallel (q : Fin k → Fin n) (R : Rect K k n) := ∀ i j, R i (q j) = 0

theorem pass_eq (A : Sq K n) (q : Fin k → Fin n) (R : Rect K k n) (xs : List (Fin k)) :
    execute A (pass q R xs) = (combine q R xs)ᵀ * A * combine q R xs := by
  induction xs generalizing A with
  | nil => simp [combine,pass,execute]
  | cons i xs ih =>
    change execute ((fork (q i) (R i))ᵀ * A * fork (q i) (R i)) (pass q R xs) = _
    rw [ih,combine,transpose_mul]
    simp only [Matrix.mul_assoc]

theorem group_eq (A : Sq K n) (q : Fin k → Fin n) (R : Rect K k n) :
    execute A (group q R) = (spread q R)ᵀ * A * spread q R := pass_eq .. 

omit [Field K] in
theorem group_length (q : Fin k → Fin n) (R : Rect K k n) : (group q R).length = k := by
  simp [group,pass]

omit [Field K] in
theorem group_events (q : Fin k → Fin n) (R : Rect K k n) :
    events (group q R) = (List.finRange k).map (fun i => general (q i) (R i)) := by
  simp [group,pass,events,List.filterMap_map,Function.comp_def]

omit [Field K] in
theorem group_taps (q : Fin k → Fin n) (R : Rect K k n) : taps (group q R) = k := by
  simp [taps,group_events]

omit [Field K] in
theorem group_exception (q : Fin k → Fin n) (R : Rect K k n) :
    exceptions (group q R) = k := by
  simp [exceptions,mass,group_events,general,flagged,Function.comp_def]

theorem group_bounded (q : Fin k → Fin n) (R : Rect K k n) : Bounded (group q R) 0 := by
  constructor
  · intro g h
    rw [group_events] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [Gate.Valid,general]
  · intro x; simp [touches,mass,group_events,general,flagged,Function.comp_def]

variable {R : Rect K k n}

theorem Parallel.act (t : Parallel q R) (A : Sq K n) (xs : List (Fin k)) (i j : Fin n) :
    (A * combine q R xs) i j = A i j + (xs.map fun x => A i (q x)*R x j).sum := by
  induction xs generalizing A with
  | nil => simp [combine]
  | cons x xs ih =>
    rw [combine,← Matrix.mul_assoc,ih]
    simp only [right_fork,t _ _,mul_zero,add_zero,List.map_cons,List.sum_cons,add_assoc]

theorem Parallel.right (t : Parallel q R) (A : Sq K n) (i j : Fin n) :
    (A * spread q R) i j = A i j + ∑ x, A i (q x)*R x j := by
  rw [spread,t.act,← List.ofFn_eq_map,List.sum_ofFn]

theorem Parallel.unchanged (t : Parallel q R) (A : Sq K n) (i j : Fin n)
    (z : ∀ x, R x j = 0) : (A * spread q R) i j = A i j := by
  rw [t.right]; simp [z]

end
end FastLDMI.Material
