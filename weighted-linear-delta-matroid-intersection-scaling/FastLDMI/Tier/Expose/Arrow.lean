import FastLDMI.Tier.Expose.Section

/-! # Fused linear change contributed by an unsealed opening -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q p : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


def F (s : Traverse.Entry V K) := fan s.origin s.item.row
def contact (s : Traverse.Entry V K) : Matrix V V K :=
  Matrix.of fun i j => if i ∈ s.item.scope ∧ j ∈ s.item.scope then s.item.low.B i j else 0
def arrow (s : Traverse.Entry V K) := fuse s.origin s.item.row (contact s)

theorem support (x : Traverse.State V K) (h : V) (l : ℤ) (z : Traverse.View V K) (i : V) :
    i ∈ (write x h l z).item.scope ↔ x.m i = h := Unroll.mem_covers .. 

theorem local_contact (x : Traverse.State V K) (h : V) (l : ℤ) (z : Traverse.View V K)
    (i j : V) : contact (write x h l z) i j =
    if x.m i = h ∧ x.m j = h then z.below.B i j else 0 := by
  simp only [contact,of_apply,support];rfl

theorem aligned_c (x : Traverse.State V K) (h : V) (l : ℤ) (z : Traverse.View V K) :
    Aligned x.m (contact (write x h l z)) := by
  intro i j v
  rw [local_contact] at v
  split at v
  next p => exact p.1.trans p.2.symm
  contradiction

namespace Opens
variable (o : Opens s a b P x L h l z N)
include o

theorem hub : (write x h l z).origin = h := (ordinary o.opened o.plain).1

theorem aligned_f : Aligned x.m (F (write x h l z)) := by
  intro i j v
  by_cases u : i = h
  · subst i
    rw [F,o.hub,fan,updateRow_self] at v
    rw [o.opened.fixed]
    exact Eq.symm (by_contra fun p => v (if_neg p))
  rw [F,o.hub,fan,updateRow_ne u] at v
  exact Aligned.one x.m v

theorem aligned : Grouped x.m (arrow (write x h l z)) :=
  o.aligned_f.basis.mul (aligned_c ..).slide

theorem unit : IsUnit (F (write x h l z)).det := fan_unit (Stream.good o.opened).row

theorem left (t : Span (x.part h) e) : block e L =
    block e (arrow (write x h l z)) * block e (splice x.m h L N) := by
  obtain ⟨i,r⟩ := t.fill _ o.opened.fixed
  have m : ∀ i, x.m (e i) = h := t.mem
  have b : Closed x.m (x.part h) := by intro i j u;unfold State.part;rw [u]
  have row : (write x h l z).item.row ∘ e = z.row ∘ e :=
    funext fun i => if_pos (m i)
  have cell : (contact (write x h l z)).submatrix e e = z.below.B.submatrix e e := by
    ext i j;rw [submatrix_apply,local_contact,if_pos ⟨m i,m j⟩];rfl
  have sec : block e (splice x.m h L N) = block e N := by
    exact block_eq t (fun _ _ p q => if_pos ⟨p,q⟩)
  rw [arrow,sub_fuse t (r.trans o.hub.symm) (o.aligned_f.split b) (Stream.good o.opened).row,
    sec,row,cell]
  exact o.link.map t i r

end Opens
end
end FastLDMI.Tier.Expose
