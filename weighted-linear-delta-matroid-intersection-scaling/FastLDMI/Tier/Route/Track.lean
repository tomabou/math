import FastLDMI.Tier.Reform.Plan

/-! # Recovering the staged partitions from a charged opening -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}

inductive Step (policy : Policy) :
    Traverse.State V K → Traverse.Entry V K → Traverse.State V K → Prop
  | openAt {x : Traverse.State V K} {h a b d w} (v : Opened policy x a b h d w) :
    Step policy (descend x h d w) (write x h d w) x

structure Track (policy : Policy) (F : Jobs V K k) where
  stage : ℕ → Traverse.State V K
  bottom : Stop policy (stage 0)
  valid : ∀ t, ∃ a b, Valid policy (stage t) a b
  step : ∀ i : Fin k, Step policy (stage i) (F i) (stage (i.val+1))

def snoc (policy : Policy) (y : Traverse.State V K) (s : Traverse.Entry V K)
    (p : Track policy es.get) (v : ∃ a b, Valid policy y a b)
    (g : Step policy (p.stage es.length) s y) : Track policy (es ++ [s]).get := by
  let z := fun n => if n ≤ es.length then p.stage n else y
  refine ⟨z,?_,?_,?_⟩
  · simp only [z,if_pos (Nat.zero_le _)]
    exact p.bottom
  · intro n
    unfold z
    split
    · exact p.valid n
    exact v
  intro i
  have h := i.isLt
  simp only [List.length_append,List.length_singleton] at h
  rw [List.get_eq_getElem]
  by_cases d : i.val < es.length
  · simp only [z,if_pos d.le,if_pos (show i.val+1 ≤ es.length from d),
      List.getElem_append_left d]
    exact p.step ⟨_,d⟩
  have u : i.val = es.length := by omega
  rw [List.getElem_append_right (by omega)]
  simpa only [z,u,if_pos le_rfl,if_neg (Nat.not_succ_le_self _),
    Nat.sub_self,List.getElem_cons_zero] using g

theorem trajectory (z : Walk policy x a b es y c p) :
    ∃ v : Track policy es.get, v.stage 0 = x ∧ v.stage es.length = y := by
  induction z with
  | nil v g =>
    exact ⟨⟨fun _ => x,g,fun _ => ⟨_,_,v⟩,fun i => Fin.elim0 i⟩,rfl,rfl⟩
  | @snoc y c p h d w u t es z b _ _ ih =>
    obtain ⟨r,f,g⟩ := ih
    have j : Step policy (r.stage es.length) (write y h d w) y := by
      rw [g]
      exact Step.openAt b
    refine ⟨snoc _ _ _ r ⟨_,_,b.valid⟩ j,?_,?_⟩ <;> simp [snoc,f]

theorem restore {U : Store V K} {Z : Bin V K} {w : Report V K r.len}
    (z : Stream.Output r policy U Z c p x w a b) :
    ∃ v : Track policy w.events, v.stage 0 = x ∧ v.stage w.tape.length = beginFrom U Z := by
  rw [z.records]
  exact trajectory z.walk

namespace Step
variable (z : Step policy x s y)
include z

theorem positive : 0 < s.item.len := by
  cases z with | openAt v => exact v.positive

theorem good : Good s := by
  cases z with | openAt v => exact Stream.good v

theorem scope (i : V) : i ∈ s.item.scope ↔ y.m i = s.item.hub := by
  cases z with | openAt => exact Unroll.mem_covers ..

theorem finer (h : x.m i = x.m l) : y.m i = y.m l := by
  cases z with | openAt v => exact v.finer h

theorem closed (h : x.m i = x.m l) : i ∈ s.item.scope ↔ l ∈ s.item.scope := by
  rw [z.scope,z.scope,z.finer h]

theorem outside (u : i ∉ s.item.scope) :
    x.m i = y.m i ∧ x.q i = y.q i ∧ x.nodes i = y.nodes i := by
  have m := mt (z.scope i).mpr u
  cases z with
  | openAt v =>
    exact ⟨old_m m,if_neg m,if_neg m⟩

theorem inside (u : i ∈ s.item.scope) :
    x.m i = s.item.low.m i ∧ x.q i = s.item.low.q i := by
  have m := (z.scope i).mp u
  cases z with
  | openAt v => exact ⟨new_m m,if_pos m⟩

theorem deck : s.deck.q = y.q ∧ s.deck.group = y.m := by cases z; exact ⟨rfl,rfl⟩

end Step

end
end FastLDMI.Tier.Route
