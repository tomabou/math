import Rank2.Catch.Cycle
import Rank2.Internal.PeelRoute

/-!
# Interpreting packed walk records

The output addresses agree with the mathematical sequence of vertices
and assigned equations. In particular the last visit used as the start
of the primitive cycle agrees with the cut in the search theorem.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Chase.Paid
open History Peel
variable {m k h : ℕ} {K : Type} [Field K] {l : Log m K} {g : Gauge K}

def path (u : Cover m) (e : Line m) : Trail (2*m) :=
  trail (graph u) (assignment (graph u)) (encode m e)

theorem feasible (hl : l.Sound g h) : (graph l.page).Possible := by
  obtain ⟨σ,hσ⟩ := assignable hl
  exact possible (σ:=σ) hσ

theorem encode_pick (hl : l.Sound g h) (i : Line m) :
    encode m (pick l.page i) = assignment (graph l.page) (encode m i) :=
  encoded (feasible hl) i

theorem encode_next (hl : l.Sound g h) (i : Line m) :
    encode m (next l.page i) = destination (graph l.page) (assignment (graph l.page)) (encode m i) := by
  have hp := picked hl i
  unfold next destination Graph.other
  rw [←encode_pick hl,graph_left,graph_right]
  unfold lft rgt
  cases hr : l.page.recs (pick l.page i) with
  | none =>
    rw [hr] at hp
    have he : i = pick l.page i := hp
    simpa using congrArg (encode m) he
  | some o =>
    rw [hr] at hp
    have ht : i = o.ends.l ∨ i = o.ends.r ∧ o.ends.link = true := hp
    cases hv : o.ends.link with
    | false =>
      have hi := ht.resolve_right (fun hn => by simp [hv] at hn)
      simp [dest,hv,hi]
    | true => by_cases hi : i = o.ends.l <;> simp [dest,hv,hi,Ne.symm,eq_comm]

theorem encode_jump (hl : l.Sound g h) (e : Line m) (k : ℕ) :
    encode m (jump l.page e k) =
      (destination (graph l.page) (assignment (graph l.page)))^[k] (encode m e) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [jump_add,jump_one,encode_next hl,ih]
    exact (Function.iterate_succ_apply' ..).symm

theorem path_step (hl : l.Sound g h) (e : Line m) (hk : k ≤ 2*m) :
    (path l.page e).atStep k = encode m (jump l.page e k) := by
  rw [encode_jump hl]
  exact Trail.draw_step _ _ _ hk

theorem path_eqn (hl : l.Sound g h) (e : Line m) (hk : k < 2*m) :
    (path l.page e).rowAt k = encode m (pick l.page (jump l.page e k)) := by
  rw [encode_pick hl,encode_jump hl]
  exact Trail.draw_row _ _ _ hk

theorem recent_eq (hl : l.Sound g h) (e x : Line m) (k : ℕ) :
    recent (destination (graph l.page) (assignment (graph l.page))) (encode m e) k (encode m x) =
      recent (next l.page) e k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [recent,recent,←encode_jump hl]
    have he : (next l.page)^[k] e = jump l.page e k := rfl
    rw [he]
    by_cases hx : x = jump l.page e k
    · simp [hx]
    have hy : encode m x ≠ encode m (jump l.page e k) := fun ht => hx ((encode m).injective ht)
    rw [Function.update_of_ne hx,Function.update_of_ne hy]
    exact ih

theorem path_cut (hl : l.Sound g h) (e : Line m) :
    (path l.page e).cut = tail l.page e := by
  unfold path trail draw tail beginAt
  dsimp only
  rw [←encode_jump hl]
  exact recent_eq hl _ _ _

end Rank2.Local.Chase.Paid
