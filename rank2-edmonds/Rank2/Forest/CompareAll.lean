import Rank2.Forest.Shelter
import Rank2.Forest.Leaf

/-! Choosing the discrepant scalar tests and deciding the child that
retains each obligation. No scan of whole components is repeated in
the descent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component

variable {A : Wire} {m d h n v : ℕ} {I J T K : Type}
    [Fintype I] [Online.Address I] [Field K] [DecidableEq K] {g : Gauge K} {a : A K}
    {P Q : Palette m J T K} {c : J} {N : Node m I}
    {x y : Fin m → K} {L : Capacity} {E : Engine d m J}
    {q r : Desk A m J T (count N.area)}

abbrev Readings (m : ℕ) (I : Type) := I → Option (Choice m)

def readAll (N : Node m I) (c : J) (q r : Desk A m J T (count N.area)) :
    Select A (Readings m I) :=
  Flow.collect fun i => detect c q.base r.base [N.edge i]

def action (k : Readings m I) (i : I) := (k i).elim none Prod.snd

def favor (k : Readings m I) (i : I) := (k i).isSome

theorem readAll_ok (hL : Limits L h)
    (hp : Loaded g L n q a P x (points N.area))
    (hq : Loaded g L v r a Q y (points N.area))
    (hs : StableAt N c P) (ht : StableAt N c Q) :
    Selects g (readAll N c q r) a
      (fun k => ∀ i, Outcome c P Q [N.edge i] (k i)) (Fintype.card I*L.rate) L.peak := by
  have hh (i : I) : Selects g (detect c q.base r.base [N.edge i]) a
      (Outcome c P Q [N.edge i]) L.rate L.peak :=
    (detected hp.supplies hq.supplies
      (fun e he => by obtain rfl := List.mem_singleton.mp he; exact hs.safe i)
      (fun e he => by obtain rfl := List.mem_singleton.mp he; exact ht.safe i)).weaken
        hL.detect hL.detectH
  simpa [readAll] using
    Selects.collect (v := fun _ => L.rate) hh

omit [DecidableEq K] [Fintype I] [Online.Address I] in
theorem readAll_proof {k : Readings m I}
    (he : ∀ i, Outcome c P Q [N.edge i] (k i))
    (hd : ∀ i, Distinct c (N.edge i) P Q) :
    ∀ i, proof c P Q (N.edge i,action k i) := by
  intro i
  specialize he i
  unfold action
  cases hr : k i with
  | none =>
    rw [hr] at he
    exact (hd i (he _ (by simp))).elim
  | some a =>
    rcases a with ⟨e,u⟩
    rw [hr] at he
    obtain rfl := List.mem_singleton.mp he.1
    exact he.2.1

omit [DecidableEq K] [Fintype I] [Online.Address I] in
theorem readAll_favor {k : Readings m I}
    (he : ∀ i, Outcome c P Q [N.edge i] (k i)) :
    ∀ i, favor k i = true ↔ Distinct c (N.edge i) P Q := by
  intro i
  specialize he i
  unfold favor
  cases hr : k i with
  | none =>
    rw [hr] at he
    exact ⟨by simp,fun h => (h (he _ (by simp))).elim⟩
  | some a =>
    rcases a with ⟨e,u⟩
    rw [hr] at he
    obtain rfl := List.mem_singleton.mp he.1
    exact ⟨fun _ => he.2.2,fun _ => rfl⟩

abbrev Marks (m : ℕ) (I : Type) := (Fin m → Fin 2) × (Fin m → Fin 2) × (I → Which)

def mark (N : Node m I) (c : J) (q r : Desk A m J T (count N.area)) :
    Select A (Marks m I) :=
  (anchors N.area c q.base).bind fun a =>
    (anchors N.area c r.base).bind fun b =>
      (readAll N c q r).bind fun k => .label (a,b,action k)

def Marked (N : Node m I) (c : J) (P Q : Palette m J T K) (e : Marks m I) :=
  Clear P.read (shelter N c e.1) ∧ Clear (against c P Q).read (secure N c e.2.1 e.2.2)

theorem mark_ok [Fintype J] (hE : Rated E L) (hL : Limits L h)
    (hp : Loaded g L n q a P x (points N.area))
    (hq : Loaded g L v r a Q y (points N.area)) (hd : Diff N c P x Q y) :
    Selects g (mark N c q r) a (Marked N c P Q) (3*N.mass*L.rate) L.peak := by
  have hw : count N.area*(L.limit+2) ≤ N.mass*L.rate :=
    Nat.mul_le_mul N.width (by have := hE.affordable; omega)
  have hh : L.lazyMax ≤ L.peak := (le_max_right _ _).trans
    (hE.ready_height.trans hE.peak_le)
  have hu : Fintype.card I*L.rate ≤ N.mass*L.rate :=
    Nat.mul_le_mul_right _ (by unfold Node.mass; omega)
  have h₁ := (anchors_ok N.area c hp.supplies).weaken hw hh
  have h₂ := (anchors_ok N.area c hq.supplies).weaken hw hh
  have h₃ := (readAll_ok hL hp hq hd.left hd.right).weaken hu le_rfl
  unfold mark
  refine (h₁.bind (v := N.mass*L.rate + N.mass*L.rate) (b := L.peak) ?_).weaken
    (by ring_nf; omega) (by omega)
  intro i hi
  refine (h₂.bind (v := N.mass*L.rate) (b := L.peak) ?_).weaken le_rfl (by omega)
  intro j hj
  exact h₃.map fun k hk => ⟨hd.left.clear hi,
    secure_iff.mpr ⟨hd.right.clear hj,readAll_proof hk hd.distinct⟩⟩

end Rank2.Forest.Secant
