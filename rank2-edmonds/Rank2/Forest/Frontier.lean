import Rank2.Forest.Shelf

/-! Collecting all exterior tests for the components below the
cutoff. Their total number of tested rows is bounded by twice m. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Reserve
open Internal Circuit Space
open scoped Classical

variable {m p d w h t k : ℕ} {K I J : Type} [Field K] [Fintype I] [DecidableEq I]
    {Y O : Memory m p} {C C₀ : Mid m K} {R R₀ : EntryTable m p K}
    {v u : Probe p K} {e : I → Line m} {j : Y.forest.Chosen}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A Y}
    {H : Tracks O Y} {a : Archive O} {F : Matrix J (Line m) K}
    {U : Matrix I (Line m) K} {r : Y.nodes → Shelf A m}

def Response (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K)
    (k : ℕ) (i : Y.nodes) : Option (Ray m p) → Prop
  | none => ∀ h : Y.forest.selected i = true, Inner.size Y.forest i ≤ k →
      Y.forest.exteriorTable C (R*v) ⟨i,h⟩ = 0
  | some r => i ∈ Ballot.targets Y k ∧ r.Valid Y.forest.active (Y.forest.set i) C R v u

variable [DecidableEq K] {z : Bank A (Line m) I} {b : Bank A (Line m) Unit}

def respondOn (H : Tracks O Y) (a : Archive O) (s : Sight A Y)
    (e : I → Line m) (b : Bank A (Line m) Unit) (z : Bank A (Line m) I)
    (r : Y.nodes → Shelf A m) (U : Finset Y.nodes) (t : a.Advice H) (i : Y.nodes) : Select A (Option (Ray m p)) :=
  if hi : i ∈ U ∧ Y.forest.selected i = true then
    inspect H a s e b z ⟨i,hi.2⟩ (r i) (t i)
  else .label none

def respond (H : Tracks O Y) (a : Archive O) (s : Sight A Y)
    (e : I → Line m) (b : Bank A (Line m) Unit) (z : Bank A (Line m) I)
    (r : Y.nodes → Shelf A m) (k : ℕ) (t : a.Advice H) (i : Y.nodes) : Select A (Option (Ray m p)) :=
  respondOn H a s e b z r (Ballot.targets Y k) t i

def Equipped (Y : Memory m p) (g : Gauge K) (x : A K)
    (r : Y.nodes → Shelf A m) (M : Mid m K)
    (e : I → Line m) (U : Matrix I (Line m) K) (k d t : ℕ) :=
  ∀ i ∈ Ballot.targets Y k, (r i).Valid g x M (Y.forest.set i) e U d t

theorem responded (hr : Reserve H a C₀ R₀ C R v u F U e)
    (hs : s.Ready g x C R v u w h) (hb : Delivers g b x (R*v) d t)
    (hz : Delivers g z x ((C*Y.forest.Q C (R*v)).submatrix id e) d t)
    (hf : Equipped Y g x r (C*Y.forest.Q C (R*v)) e U k d t)
    {t₀ : a.Advice H} (ht : ∀ j, t₀ j = none → a.Absorbed H j) (i : Y.nodes) :
    Selects g (respond H a s e b z r k t₀ i) x (Response Y C R v u k i)
      (Sight.thirdCost m w d (count (Y.forest.set i)) (2*Fintype.card I))
      (max (4*t+7) (Sight.peak h)) := by
  unfold respond respondOn
  split
  · next hi =>
    refine (hr.inspected (j := ⟨i,hi.2⟩) hs hb hz (hf i hi.1) (ht i)).change ?_
    rintro (_|y) hy
    · exact fun _ _ => hy
    · exact ⟨hi.1,hy⟩
  next hi =>
  exact Selects.label (fun h₁ h₂ => (hi ⟨Ballot.target.mpr ⟨h₁,h₂⟩,h₁⟩).elim)

def frontsOn (H : Tracks O Y) (a : Archive O) (s : Sight A Y)
    (e : I → Line m) (b : Bank A (Line m) Unit) (z : Bank A (Line m) I)
    (r : Y.nodes → Shelf A m) (U : Finset Y.nodes) : Select A (Y.nodes → Option (Ray m p)) :=
  (a.outgoing H).bind fun t => Flow.assured (respondOn H a s e b z r U t)

def fronts (H : Tracks O Y) (a : Archive O) (s : Sight A Y)
    (e : I → Line m) (b : Bank A (Line m) Unit) (z : Bank A (Line m) I)
    (r : Y.nodes → Shelf A m) (k : ℕ) : Select A (Y.nodes → Option (Ray m p)) :=
  frontsOn H a s e b z r (Ballot.targets Y k)

def directCost (m w d n : ℕ) := m*2*(2*n)*(4*d+7) + m*Sight.work m w

def frontCost (m w d n : ℕ) := 47*m*levels m + directCost m w d n

theorem cost_bound (Y : Memory m p) (w d n : ℕ) :
    (∑ i, Sight.thirdCost m w d (count (Y.forest.set i)) (2*n)) ≤ directCost m w d n := by
  simp only [Sight.thirdCost,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (total_count_le _ Y.cover.apart))))
    (Nat.mul_le_mul_right _ (Y.cover.bound.trans (Charge.count_le _)))

theorem collected (hr : Reserve H a C₀ R₀ C R v u F U e)
    (hs : s.Ready g x C R v u w h) (hb : Delivers g b x (R*v) d t)
    (hz : Delivers g z x ((C*Y.forest.Q C (R*v)).submatrix id e) d t)
    (hf : Equipped Y g x r (C*Y.forest.Q C (R*v)) e U k d t) :
    Selects g (fronts H a s e b z r k) x (fun t => ∀ i, Response Y C R v u k i (t i))
      (frontCost m w d (Fintype.card I)) (max (4*t+7) (Sight.peak h)) := by
  refine ((Archive.outgoing_ok g x H hr.archive hr.origin).bind
    (v:=directCost m w d (Fintype.card I)) (b:=max (4*t+7) (Sight.peak h)) ?_).weaken
    le_rfl (max_le (Nat.zero_le _) le_rfl)
  intro t₀ ht
  have hp := Selects.assured (F := respond H a s e b z r k t₀) (U := Response Y C R v u k)
    (v := fun i => Sight.thirdCost m w d (count (Y.forest.set i)) (2*Fintype.card I))
    (hr.responded hs hb hz hf ht)
  exact hp.weaken (cost_bound Y w d (Fintype.card I)) le_rfl

end Rank2.Forest.Reserve

