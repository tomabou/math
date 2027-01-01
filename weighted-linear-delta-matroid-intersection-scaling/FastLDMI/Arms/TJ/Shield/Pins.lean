import FastLDMI.Arms.TJ.Shield.Anchor

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

structure Pins (V : Type) where
  mask : Finset V
  label : V → Option ℕ
  owner : ℕ → Option V

variable {Y : Pins V}

structure Assigned (D : Finset V) (m : V → V) (A : Site V K)
    (F : TF.Book V K n) (Y : Pins V) : Prop where
  marked : ∀ i, i ∈ Y.mask ↔ exposed D m A i
  slot : ∀ p : Fin n, ∀ i, Y.owner p.val = some i ↔ i ∈ Y.mask ∧ F.starts (Star.unitVec K i) p
  label : ∀ i ∈ Y.mask, ∀ p : Fin n, F.starts (Star.unitVec K i) p → Y.label i = some p.val

def locked (Y : Pins V) (F : TF.Book V K n) : TF.Book V K n :=
  ⟨fun p => match Y.owner p.val with
    | none => drop Y.mask (F.arm p)
    | some i => Star.unitVec K i,F.pick⟩

namespace Assigned

theorem zero_entry (a : Assigned D m A F Y) (v : F.Rule h B A)
    (q : Sparse h B A.zone D m) (g : Y.owner p.val = none)
    (e : F.before r p) (u : i ∈ Y.mask) : r i * F.arm p i = 0 := by
  have l := (a.marked _).mp u
  obtain ⟨j,z⟩ := exposed_start v l
  rcases lt_trichotomy j p with y|rfl|y
  · exact mul_eq_zero_of_left ((anchor_test v q l z (fun i d => e i (d.trans y))).mpr
      (e _ y)) _
  · rw [(a.slot _ _).mpr ⟨u,z⟩] at g
    contradiction
  rw [←Star.unit_dot i (F.arm p),z.1 _ y,mul_zero]

theorem equivalent (a : Assigned D m A F Y) (v : F.Rule h B A)
    (q : Sparse h B A.zone D m) : Equivalent F (locked Y F) := by
  refine ⟨rfl,?_⟩
  intro r p e
  dsimp only [locked]
  cases g : Y.owner p.val with
  | none =>
    have b : r ⬝ᵥ drop Y.mask (F.arm p) = r ⬝ᵥ F.arm p := by
      apply sum_congr rfl
      intro i _
      by_cases d : i ∈ Y.mask
      · rw [drop,if_pos d,mul_zero,a.zero_entry v q g e d]
      rw [drop,if_neg d]
    rw [b]
  | some i =>
    obtain ⟨m,t⟩ := (a.slot _ _).mp g
    rw [Star.dot_unit]
    exact anchor_test v q ((a.marked _).mp m) t e

theorem isolated (a : Assigned D m A F Y) (v : F.Rule h B A)
    (b : exposed D m A i) :
    ∃ p, Y.label i = some p.val ∧ (locked Y F).arm p = Star.unitVec K i ∧
      ∀ q, q ≠ p → (locked Y F).arm q i = 0 := by
  obtain ⟨p,y⟩ := exposed_start v b
  have l := (a.marked _).mpr b
  refine ⟨p,a.label _ l p y,by simp [locked,(a.slot _ _).mpr ⟨l,y⟩],?_⟩
  intro q t
  dsimp only [locked]
  cases e : Y.owner q.val with
  | none => exact if_pos l
  | some j =>
    have z : i ≠ j := by
      rintro rfl
      have m := (a.slot _ _).mp e
      exact t (Fin.ext (Option.some.inj ((a.label _ l q m.2).symm.trans (a.label _ l p y))))
    simp [z]

end Assigned

end Shield

end
end FastLDMI.Arms.TJ
