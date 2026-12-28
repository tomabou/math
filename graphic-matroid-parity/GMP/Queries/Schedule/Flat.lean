import GMP.Queries.Schedule.Query

/-!
# At the last level the correction vanishes

There are no historical cuts at the current date in a family
that changes the tour on every opening. A constant is added to
each of an even number of coordinates.
-/

namespace GMP.Queries.Schedule

open Levels Channels
open Epoch (Protocol)
open Anchor (Guide Item Tuple Entry Cuts Request Within tokens)
open Keys (Bit)

variable {R V Z : Type} {v : Kind} {d b L h M a t c : ℕ} {s : Frame}
  {q : Picture R V v} {r : Routines R Z v.d b} {p : Protocol V (Item R) Z}
  {u : V} {z : Z} {P : Item R → Prop} {value : Item R → Bit}

theorem constant_sum {f : ℕ → Bit}
    (same : ∀ i < L, ∀ j < L, f i = f j)
    (x : Tuple (d+1)) (a : Within (d+1) x L) :
    sumOn f (tokens (d+1) x) = 0 := by
  induction d with
  | zero =>
    change ℕ × ℕ at x
    change ∀ i ∈ [x.1,x.2], i < L at a
    change sumOn f [x.1,x.2] = 0
    simp only [sumOn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [same x.1 (a _ List.mem_cons_self) x.2 (a _ (by exact List.mem_cons_of_mem _ List.mem_cons_self)),
      CharTwo.add_self_eq_zero]
  | succ d ih =>
    have hb := List.forall_mem_append.mp (show ∀ i ∈ tokens (d+1) x.1 ++ tokens (d+1) x.2,
      i < L from a)
    change sumOn f (tokens (d+1) x.1 ++ tokens (d+1) x.2) = 0
    rw [sumOn,List.map_append,List.sum_append]
    exact (congrArg₂ (·+·) (ih _ hb.1) (ih _ hb.2)).trans (add_zero _)

theorem opened {v : Kind} (e : v ≠ .upper) (t : ℕ) : atOpen v t = t := by
  cases v <;> first | rfl | contradiction

theorem CheckedAt.none (w : CheckedAt r q p s L h) (ne : v ≠ .upper)
    (x : p.active u z P) (c i : ℕ) : ¬ q.cuts u (p.date u) c i := by
  obtain ⟨_,_,out⟩ := (w.first x).old
  rw [opened ne] at out
  have k : s.K v = 0 := by cases v <;> first | rfl | contradiction
  intro e
  obtain ⟨_,_,lt,_⟩ := out _ _ e
  omega

theorem CheckedAt.here (w : CheckedAt r q p s L h) (n : Parameters s L h M a)
    (ne : v ≠ .upper) (x : p.query u z P value) :
    ∃ y : Request b, (r.key (z,p.date u)).1 = (z,y) ∧ (r.key (z,p.date u)).2 ≤ r.rate h ∧
      ∀ i, P i → Anchor.score (v.d+1) b h (i,q.label u (p.date u) i) y = value i := by
  have pick : Relevant v (p.date u) (p.date u) := ⟨le_rfl,fun e => (ne e).elim⟩
  obtain ⟨active,_,f⟩ := w.query x
  obtain ⟨y,g,eq,cost,small,rfl,k,flat,hit⟩ := f _ pick
  have same : ∀ i < L, ∀ j < L, k i = k j :=
    fun i hi j hj => flat _ hi _ hj (fun q hq => (w.none ne active _ q hq).elim)
  refine ⟨y,eq,cost,?_⟩
  intro i ok
  obtain ⟨channel,fit⟩ := (w.view active _ pick).bound i ok
  apply Channels.exact small (channel.trans_le n.channels)
    (fun _ h => (fit _ h).trans_le n.span) g
  intro e
  have ok' : P (y.1,i.2) := by rw [← e]; exact ok
  rw [hit _ ok',Picture.items,← e,constant_sum same _ fit,add_zero]

end GMP.Queries.Schedule
