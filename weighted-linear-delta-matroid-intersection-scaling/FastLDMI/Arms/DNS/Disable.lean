import FastLDMI.Arms.DNS.Prepare
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Removing an active column and repairing its ancestors -/

namespace Seg
variable {C : Cells V} {f : V → Option V} {L R T : Seg V}
    {l u' v' : List V} [DecidableEq K]


def repair (B : Matrix V V K) (l : List V) (m : ℕ) (C : Cells V)
    (L R : Seg V) (t : ℕ) : Measured (Seg V) :=
  let w := fill B l L R
  ⟨.fork m C w.result L R,t+w.time+
    steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.add,.jump,
      .read,.read,.read,.read,.read,.jump,.read,.read,.write,.write,.write,.write,.write,.write]⟩

def disable (B : Matrix V V K) (l : List V) : ℕ → Seg V → Measured (Seg V)
  | _,.leaf v _ => ⟨.leaf v false,steps [.read,.jump,.read,.write,.write,.write]⟩
  | i,.fork m C _ L R =>
    if i < m then
      let p := disable B l i L
      repair B l m C p.result R p.time
    else
      let p := disable B l (i-m) R
      repair B l m C L p.result p.time

structure Disabled (B : Matrix V V K) (l : List V) (n k : ℕ)
    (T : Seg V) (x : V) (p : Measured (Seg V)) : Prop where
  ready : Ready B l.toFinset n p.result
  cover : p.result.cover = T.cover
  live : p.result.live = T.live.erase x
  pot : p.result.pot l.toFinset k = T.pot l.toFinset k
  time : p.time ≤ tariff l.length*(n+1)

theorem repair_time (B : Matrix V V K) (l : List V) (m : ℕ) (C : Cells V)
    (L R : Seg V) {z : ℕ} (p : z ≤ tariff l.length*(n+1)) :
    (repair B l m C L R z).time ≤ tariff l.length*(n+1+1) := by
  have y := fill_time B l L R
  rw [Nat.mul_succ]
  simp only [repair,steps,List.length_cons,List.length_nil]
  unfold tariff at *
  omega

theorem Ready.disable (k : ℕ) (p : Ready B l.toFinset n T) (h : x ∈ T.cover) :
    Disabled B l n k T x (T.disable B l (T.cover.idxOf x)) := by
  induction p with
  | leaf n v on =>
    rw [Seg.cover,List.mem_singleton] at h
    subst v
    refine ⟨.leaf _ _ _,rfl,?_,rfl,?_⟩
    · cases on <;> simp [Seg.disable,Seg.live]
    simp only [Seg.disable,steps,List.length_cons,List.length_nil,Nat.mul_succ]
    unfold tariff
    omega
  | @fork n m C f L R a b u d g _ left right =>
    rw [Seg.cover,List.mem_append] at h
    rw [Seg.cover,Seg.disable,← u]
    have w := (List.nodup_append.mp d).2.2
    by_cases e : x ∈ L.cover
    · rw [List.idxOf_append_of_mem e,if_pos (List.idxOf_lt_length_of_mem e)]
      have r := left e
      have h : x ∉ R.live := fun z => w x e x (mem_cover z) rfl
      refine ⟨.fork r.ready b (by rw [r.cover]) (by rw [r.cover];exact d)
        (g.restrict ?_) (r.ready.fill b rfl),?_,?_,?_,repair_time _ _ _ _ _ _ r.time⟩
      · rw [r.live]
        exact union_subset_union (erase_subset _ _) (Subset.refl _)
      · simp only [repair,Seg.cover,r.cover]
      · simp only [repair,Seg.live,r.live]
        ext y
        by_cases q : y = x <;> simp [q,h]
      simp only [repair,Seg.pot,r.pot]
    rw [List.idxOf_append_of_notMem e,if_neg (by omega),Nat.add_sub_cancel_left]
    have r := right (h.resolve_left e)
    have h : x ∉ L.live := fun z => e (mem_cover z)
    refine ⟨.fork a r.ready rfl (by rw [r.cover];exact d)
      (g.restrict ?_) (a.fill r.ready rfl),?_,?_,?_,repair_time _ _ _ _ _ _ r.time⟩
    · rw [r.live]
      exact union_subset_union (Subset.refl _) (erase_subset _ _)
    · simp only [repair,Seg.cover,r.cover]
    · simp only [repair,Seg.live,r.live]
      ext y
      by_cases q : y = x <;> simp [q,h]
    simp only [repair,Seg.pot,r.pot]

end Seg

end FastLDMI.Arms.DNS
