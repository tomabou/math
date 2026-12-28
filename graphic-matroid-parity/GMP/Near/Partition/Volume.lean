import GMP.Near.Partition.BuildCost

/-!
# Volume of both sampled partitions

Sampling is on occurrences. Ceiling effects contribute only an
additive constant in each global tape, including empty rectangles.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Near.Visit GMP.Near.Codec GMP.Near.Route GMP.Near.Archive

def stationsFactor (k : ℕ) := arity k*9*5
def slotFactor (f : Bool) (k : ℕ) := stationsFactor k*copies f k
def firstFactor (k : ℕ) := 1+2*arity k
def secondFactor (k : ℕ) := 160*firstFactor k+2*(stationsFactor k*arity k)+1
def graphFactor (k : ℕ) := secondFactor k*(5*37*34*2*128)

def mass {k : ℕ} (z : Both k) := z.1.1.M*Near.width z.1.1.1.1.1
def unit {k : ℕ} (z : Both k) := z.1.1.R+mass z/z.1.1.config.G+1

variable {k M W N G b B : ℕ} {z : Both k} {f : Bool}

theorem samples (pos : 0 < G) (bound : N ≤ b*M) :
    Sample.count N G ≤ b*(M/G+1) := by
  by_contra! past
  have enough : M ≤ (M/G+1)*G := by
    apply le_of_lt
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have bad := (Sample.count_iff pos).mp past
  rw [Nat.mul_assoc] at bad
  exact (Nat.not_lt_of_le (bound.trans (Nat.mul_le_mul_left _ enough))) bad

theorem measure_width (n : ℕ) : 1 ≤ Near.width n := Nat.succ_pos _

theorem station_bound (k n : ℕ) : stations k (Rake.rounds n) ≤ stationsFactor k*Near.width n := by
  have le : Rake.rounds n+1 ≤ 9*Near.width n := by unfold Rake.rounds Near.width; omega
  unfold stations steps stationsFactor
  exact (Nat.mul_le_mul_right 5 (Nat.mul_le_mul_left (arity k) le)).trans_eq (by ac_rfl)

theorem StoredBoth.height (h : StoredBoth f z) : z.x.H = Rake.rounds z.1.1.1.1.1 := by
  change z.1.1.config.H = _
  rw [h.first.config]
  rfl

theorem StoredBoth.bounds (h : StoredBoth f z) :
    z.1.1.config.N = 2*z.1.1.1.1.1+1 ∧ z.1.1.config.K = 4*z.1.1.1.1.1+1 ∧
      z.1.1.config.D = z.1.1.1.1.2.2.1 ∧ z.1.1.config.G = z.1.1.1.1.2.2.2 := by
  rw [h.first.config]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem mass_le (z : Both k) : z.1.1.M ≤ mass z :=
  Nat.le_mul_of_pos_right _ (measure_width _)

theorem StoredBoth.stations (h : StoredBoth f z) :
    secondSize k z.1 ≤ stationsFactor k*mass z := by
  have le : z.1.L ≤ stationsFactor k*Near.width z.1.1.1.1.1 := by
    change Codec.stations k z.x.H ≤ _
    rw [h.height]
    exact station_bound ..
  unfold secondSize mass
  exact (Nat.mul_le_mul_left _ le).trans_eq (by ac_rfl)

theorem StoredBoth.slots (h : StoredBoth f z) : positions f k z ≤ slotFactor f k*mass z :=
  (Nat.mul_le_mul_right (copies f k) h.stations).trans_eq (by unfold slotFactor; ac_rfl)

theorem archive_bound (pos : 0 < G) (le : N ≤ B*M) :
    archiveSize W N k G ≤ W+2*(B*arity k)*(M/G+1)+1 := by
  have small : N*arity k ≤ B*arity k*M :=
    (Nat.mul_le_mul_right _ le).trans_eq (by ac_rfl)
  unfold archiveSize Sample.slots
  rw [Nat.mul_assoc 2]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (samples pos small)) _) _

theorem StoredBoth.first_volume (h : StoredBoth f z) :
    z.x.a.size ≤ firstFactor k*unit z := by
  have size : z.x.a.size = archiveSize z.1.1.R z.1.1.M k z.1.1.config.G :=
    h.first.built.size.trans (by rw [h.first.sheet.size])
  rw [size]
  have bound := archive_bound (W := z.1.1.R) (k := k) (B := 1)
    h.built.setup.positive (by simpa using mass_le z)
  rw [firstFactor,Nat.add_mul,one_mul]
  rw [one_mul] at bound
  have le := Nat.mul_le_mul_left (2*arity k)
    (show mass z/z.1.1.config.G+1 ≤ unit z by unfold unit; omega)
  have low : z.1.1.R+1 ≤ unit z := Nat.add_le_add_right (Nat.le_add_right _ _) _
  omega

theorem StoredBoth.second_volume (h : StoredBoth f z) :
    z.y.a.size ≤ secondFactor k*unit z := by
  have size : z.y.a.size =
      archiveSize z.1.columns (secondSize k z.1) k z.1.1.config.G :=
    h.built.size.trans (by rw [h.sheet.size])
  rw [size]
  have bound := archive_bound (W := z.1.columns) (k := k) h.built.setup.positive h.stations
  have le := Nat.mul_le_mul_left (2*(stationsFactor k*arity k))
    (show mass z/z.1.1.config.G+1 ≤ unit z by unfold unit; omega)
  have small : z.1.columns ≤ 160*firstFactor k*unit z :=
    (Nat.mul_le_mul_right 160 h.first_volume).trans_eq (by ac_rfl)
  rw [secondFactor,Nat.add_mul,Nat.add_mul,one_mul]
  exact bound.trans (Nat.add_le_add (Nat.add_le_add small le) (Nat.succ_pos _))

end GMP.Near.Partition
