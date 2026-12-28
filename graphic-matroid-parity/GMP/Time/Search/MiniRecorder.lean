import GMP.Time.Search.MiniCollection

/-!
# Maintaining adjacency and both order relations
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Recorder := State Sensor.EdgeState × Meter × Meter
abbrev Values3 := ℕ × ℕ × ℕ

def keySensor := Sensor.compareKeys Allowed sample_scalar key key (fun e => ret (key e,key e))
  (by unfold key; certify_cost) 0 (fun _ => rfl)
def levelSensor := Sensor.compareKeys Allowed sample_scalar level level (fun e => ret (level e,level e))
  (by unfold level; certify_cost) 0 (fun _ => rfl)

def recorder : Collection Sample Recorder Allowed :=
  Sensor.adjacency.collection.pair (keySensor.collection.pair levelSensor.collection)

def fields (a : Recorder) : Values3 := (a.1.2,a.2.1.2,a.2.2.2)
def levelBook (a : Recorder) : Book := a.2.2.1.1

def orderKey (x y : Sample) := key x < key y
def orderLevel (x y : Sample) := level x < level y

structure Records (k n : ℕ) (z : Entries Sample) (a : Values3) : Prop where
  edges : Represents k a.1 (relate edge n z)
  keys : Represents k a.2.1 (relate orderKey n z)
  levels : Represents k a.2.2 (relate orderLevel n z)

theorem view_fields : View Bit fields := .pair (.snd (.fst .arg))
  (.pair (.snd (.fst (.snd .arg))) (.snd (.snd (.snd .arg))))
theorem view_levelBook : View Bit levelBook := .fst (.fst (.snd (.snd .arg)))

variable {k n h : ℕ} {z : Entries Sample} {a : Recorder} {t : Kit} {e : Sample}

theorem raw (ok : recorder.ok k n z a) : Records k n z (fields a) :=
  ⟨Sensor.adjacency.reads ok.1,keySensor.reads ok.2.1,levelSensor.reads ok.2.2⟩

theorem indices (ok : recorder.ok k n z a) : ∃ r, Files k n (level ∘ z) r (levelBook a) :=
  ok.2.2.left

theorem update (g : Kit.Valid k t) (ok : recorder.ok k n z a) (bound : k ≤ 2^h)
    (room : n+1 < k) (w : Allowed k e) :
    ∃ b d, recorder.add ((t,a),h,n,e) = ((t,b),d) ∧ recorder.ok k (n+1) (entered z n e) b ∧
      Records k (n+1) (entered z n e) (fields b) ∧ d ≤ recorder.price*(h+1) := by
  obtain ⟨b,d,r,o,c⟩ := recorder.step g ok bound room w
  exact ⟨b,d,r,o,raw o,c⟩

end GMP.Search.Mini

