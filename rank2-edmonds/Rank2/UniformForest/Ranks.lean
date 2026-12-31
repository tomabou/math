import Rank2.UniformForest.Ordinal

/-! One pass to compute the cardinalities and inverse offsets. The
increments and both writes are performed at the first visit to a row. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

namespace Slots
variable {x : Owners n m} {i j : Fin n} {r s : Fin m}

structure Positions (n m : ℕ) where
  size : Vector ℕ m
  index : Vector ℕ n

structure Prefix (x : Owners n m) (k : ℕ) (z : Positions n m) : Prop where
  size : ∀ r : Fin m, z.size.get r = seen x r.val k
  index : ∀ i : Fin n, i.val < k → ∀ r : Fin m, x.get i = some r →
    z.index.get i = seen x r.val i.val

/-- Read the label and inspect its tag (six). For an active row read
the old count (three), increment it and update two cells (seven), and
pack the two returned handles. Include argument and result transfers. -/
def rankStep (x : Owners n m) (i : Fin n) (z : Positions n m) : Run (Positions n m) :=
  match x.get i with
  | none => .step z 10
  | some r =>
    let t := z.size.get r
    .step ⟨z.size.set r.val (t+1) r.isLt, z.index.set i.val t i.isLt⟩ 24

def ranks (x : Owners n m) :=
  pass (clear m (0 : ℕ)) fun counts =>
  pass (clear n (0 : ℕ)) fun offsets =>
    tick 6 (sweep (rankStep x) ⟨counts,offsets⟩)

theorem rank_step (i : Fin n) (z : Positions n m) (hz : Prefix x i.val z) :
    Post (rankStep x i z) 24 0 (Prefix x (i.val+1)) := by
  unfold rankStep
  cases he : x.get i with
  | none =>
    refine ⟨⟨fun r => ?_,fun j hj r hr => ?_⟩,show 10 ≤ 24 by decide,le_rfl⟩
    · rw [seen_step,he]
      simpa [Run.step] using hz.size r
    · have hn : j ≠ i := by rintro rfl;rw [he] at hr;contradiction
      exact hz.index j (by omega) r hr
  | some u =>
    refine ⟨⟨fun r => ?_,fun j hj r hr => ?_⟩,le_rfl,le_rfl⟩
    · dsimp only [Run.step]
      simp only [seen_step,get_write,he,Option.some.injEq,hz.size]
      split <;> simp_all only [add_zero]
    · dsimp only [Run.step]
      rw [get_write]
      split
      next e => subst j;rw [he] at hr;cases hr;exact hz.size _
      exact hz.index j (by omega) r hr

def ranksW (n m : ℕ) := 40*n+6*m+40

theorem ranks_ok (x : Owners n m) : Post (ranks x) (ranksW n m) 0 (Prefix x n) := by
  let z := Positions.mk (clear m 0).val (clear n 0).val
  have hx : Prefix x 0 z := ⟨fun r => by simp [z,get_clear],fun _ h => (by omega)⟩
  have hh := sweep_ok hx (rank_step (x:=x))
  refine ⟨hh.val,?_,?_⟩
  · change 6*m+6+4+(6*n+6+4+(6+(sweep (rankStep x) z).work)) ≤ _
    have h := hh.work
    unfold sweepW at h
    unfold ranksW
    omega
  · exact max_le le_rfl (max_le le_rfl hh.peak)

end Slots
end Rank2.UniformForest
