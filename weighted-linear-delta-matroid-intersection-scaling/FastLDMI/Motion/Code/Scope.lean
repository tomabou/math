import FastLDMI.Motion.Code.Blocks

/-!
# Location and isolated points of the computed decision
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Motion
open Star Polar Scan
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t : Finset V} {g : V → I}
  {s : State (H V) K} {i j : V} {d : Decision V K}

structure Scope (m : V → V) (g : V → I) (t : Finset V) (d : Decision V K) : Prop where
  group : ∀ i, g (d.group i) = g i
  live : ∀ ⦃i⦄, d.mode i ≠ .off → ∃ a ∈ t, g a = g i
  point : ∀ ⦃i⦄, (∀ j, m j = m i → j = i) → ∀ j, d.group i = d.group j → j = i

namespace Base
variable (b : Base m B t) (w : Stopped m B t) (x : s.Closed b.proper.model)
   (loc : LocalTo g B) (fixed : ∀ i, g (m i) = g i)
include x

include loc fixed in
theorem cell {a z : H V} (p : s.tag a = s.tag z) : g (erase a) = g (erase z) := by
  apply System.Near.local_map (x.valid.linked p) (g := fun i => g (erase i))
  · rintro (i|i)
    · change g (erase (head m t (inl i))) = _
      by_cases e : i ∈ t <;> simp [head,e,erase,fixed]
    rfl
  have u : LocalTo (fun i => g (erase i)) (extend B) := by
    rintro (i|i) (j|j) n
    · exact loc (show B i j ≠ 0 from n)
    all_goals exact (n rfl).elim
  exact u.map (Star.Generic.incl (H V) K)

include w in
theorem point (p : ∀ j, m j = m i → j = i)
    (e : (plan m B t s).group i = (plan m B t s).group j) : j = i := by
  by_cases n : i ∈ t
  · exact b.reserved w x e n
  have y := x.valid.linked ((b.group_iff w x).mp e)
  apply Eq.symm
  apply inl.inj (β := V)
  apply System.Near.point y
  rintro (k|k) l
  · change head m t (inl k) = head m t (inl i) at l
    rw [head,head,if_neg n] at l
    split at l
    · contradiction
    rw [p _ (inl.inj l)]
  change inr k = head m t (inl i) at l
  simp [head,n] at l

include w loc fixed

theorem local_stamp {a : H V} (u : 0 < s.stamp a) (n : s.row (problem m B t) (some a) (inl i) ≠ 0) :
    g i = g (erase a) := by
  by_contra z
  refine n (sum_eq_zero fun j _ => ?_)
  by_contra v
  obtain ⟨k,r⟩ := mul_ne_zero_iff.mp v
  have h : s.tag a = s.tag j := by
    by_cases y : j = a
    · rw [y]
    by_cases p : j = s.side a
    · rw [p,x.valid.local_col u]
    exact (r (by simp [State.vector,Scan.col,y,p])).elim
  apply z
  rw [b.cell x loc fixed h]
  cases j with
  | inl j => exact loc (show B i j ≠ 0 from k)
  | inr j => exact (k rfl).elim

theorem live (p : (plan m B t s).mode i ≠ .off) : ∃ a ∈ t, g a = g i := by
  by_contra z
  let f : V → Prop := fun j => (plan m B t s).mode j ≠ .off ∧ ¬∃ a ∈ t, g a = g j
  have a : ∀ j, f j → ∃ k, f k ∧ s.born (inl k) < s.born (inl j) := by
    rintro j ⟨r,u⟩
    have v : j ∉ t := fun e => u ⟨j,e,rfl⟩
    have t' : s.active (inl j) := by simpa [State.active,plan,Motion.lower,v] using r
    have n := x.valid.label_touch t'
    have q := x.valid.prev t'
    obtain ⟨l,_,y⟩ := b.real w x.valid v
    rw [y] at n
    cases e : s.parent (inl j) with
    | none =>
      rw [e] at n
      exact (n rfl).elim
    | some k =>
      rw [e] at q n
      have d : 0 < s.stamp k := q
      have c : g j = g (erase k) :=
        (b.cell x loc fixed (a := inl j) (z := inl l)
          (by rw [← y,x.valid.shape.fix])).trans (b.local_stamp w x loc fixed d n)
      cases k with
      | inl k =>
        change g j = g k at c
        have yk : k ∉ t := fun h => u ⟨k,h,c.symm⟩
        refine ⟨k,⟨by simpa [plan,Motion.lower,yk,State.active] using
          (x.valid.eligible d).active,by rwa [← c]⟩,?_⟩
        unfold State.born
        rw [e]
        exact x.valid.before d
      | inr k =>
        have h := x.valid.eligible d
        simp [State.free,b.artificial x k,b.artificial_tag w x] at h
  have r : ∀ N j, s.born (inl j) < N → ¬ f j := by
    intro N
    induction N with
    | zero => intro j h; omega
    | succ n ih =>
      intro j v e
      obtain ⟨k,q,y⟩ := a _ e
      exact ih k (by omega) q
  exact r _ i (Nat.lt_succ_self _) ⟨p,z⟩

theorem scope : Scope m g t (plan m B t s) := by
  refine ⟨?_,fun _ => b.live w x loc fixed,fun _ p _ => b.point w x p⟩
  intro i
  exact b.cell x loc fixed (x.valid.shape.fix (inl i))

end Base

end FastLDMI.Motion
