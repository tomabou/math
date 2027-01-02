import NR53.WideLabCircuitHeadTally

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shuttle

open NR53 Matrix Finset Module NR53.Wedge NR53.Skew Spin Spin.Deferred
open NR53.Branched Spin.Deferred.Ledger Wedge.Recover
open Spin.Deferred.Circuit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {m n r k j o i h : ℕ} {T U : I → ℝ} {a : I → X}
  {V : Type} [Fintype V] [DecidableEq V] {g : V} {B : Base V n} {D : V → Act F n}
  {e : Fin m ↪ Fin n} {H : Form F (Fin m → F)} {σ : Fin m → Bool}
  {l : List V} {d : Desk F} {b : Flip.Board F} {x : Flank F}

def delta (u : SparseMap F) (i t : ℕ) : F :=
  u.body (u.key t) i - if u.key t = i then 1 else 0

def region (d : Desk F) (i : ℕ) := (d.log.leaf (d.item i)).1.1
def count (d : Desk F) (i : ℕ) := if d.active i then (region d i).width else 0

def swing (d : Desk F) (i : ℕ) (y : Mem F) : F :=
  y i + ∑ t : Fin (count d i), y ((region d i).key t.val) * delta (region d i) i t.val

theorem local_eq {u : Leaf F} {w : Palette} {L S : Set (Fin n)} {p : Fin n → ℤ}
    {M : (Fin n → F) ≃ₗ[F] (Fin n → F)} {Z : Form F (Fin n → F)}
    {b : Fin n} (q : Shows u w L S p M Z) (a : b ∈ L) (f : Mem F) (y : Fin n → F)
    (h : ∀ i : Fin n, f i.val = y i) :
    f b.val + ∑ t : Fin u.1.1.width, f (u.1.1.key t.val) * delta u.1.1 b.val t.val =
      y ⬝ᵥ M (axis F b) := by
  have m := SparseMap.sparse_sum q.matrix.names
    (fun j => y j * (M (axis F b) j - axis F b j))
    (fun j v => by rw [q.matrix.fixed j v,sub_self,mul_zero])
    (fun j => f j * (u.1.1.body j b.val - (if j=b.val then 1 else 0)))
    (fun j v => by rw [h,q.matrix.read j v b a];simp [axis,Pi.single_apply,Fin.ext_iff])
  rw [h]
  refine Eq.trans (congrArg (y b + ·) m) ?_
  change y b + y ⬝ᵥ (M (axis F b) - axis F b) = _
  rw [dotProduct_sub,dot_axis]
  abel

variable (q : Closing d e B D k σ H)
include q

theorem count_le (s : ∀ g, (D g).touched.ncard ≤ j) (a : Fin (span n)) :
    count d a.val ≤ j := by
  unfold count region
  split
  next v =>
    obtain ⟨g,b,m,rfl⟩ := (q.active a).mp v
    erw [q.owned _ _ m]
    have h := (q.stored.localData g).matrix.names.count
    exact h.trans_le (by rw [Set.fintypeCard_eq_ncard]; exact s g)
  exact Nat.zero_le _

theorem swing_eq (t : CutList l) (a : Fin (span n)) (f : Mem F) (y : Fin (span n) → F)
    (h : ∀ i : Fin (span n), f i.val = y i) :
    swing d a.val f = y ⬝ᵥ (middleStep D l).transfer (axis F a) := by
  by_cases v : d.active a.val = true
  · obtain ⟨g,b,m,rfl⟩ := (q.active a).mp v
    rw [q.middle_axis t _ m,incl_dot]
    unfold swing count region
    erw [ite_eq_left v,q.owned _ _ m]
    exact local_eq (q.stored.localData g) m _ (fun i => y (original n i)) (fun i => h (original n i))
  rw [(q.unused (fun g m => v ((q.active _).mpr ⟨g,m⟩)) l).1,dot_axis]
  have : IsEmpty (Fin (count d a.val)) := by simp [count,v]
  simp [swing,h]


end NR15.Shuttle
