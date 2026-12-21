import WLMI.Distances.SketchPool
import WLMI.Delay.DelayProbeCost

/-! # Static orders on the surviving targets of a blocking phase -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Model Model.Build
variable [DecidableEq K] {X : Type} {m d k t : ℕ}
open Sketch WLMI.Ordering LV
variable {l L : ℕ}

abbrev Rank (m : ℕ) := (Lex (ℝ × Lex (ℕ × Fin m)))ᵒᵈ
def rank (w : Wt m) (h : Height m) (i : Fin m) : Rank m :=
  OrderDual.toDual (toLex (w i,priority h i))

theorem rank_le {w : Wt m} {h : Height m} {i j : Fin m} :
    rank w h i ≤ rank w h j ↔
      w j < w i ∨ w j = w i ∧ priority h j ≤ priority h i :=
  Prod.Lex.le_iff

abbrev By (m : ℕ) := Wt m × Height m
abbrev Test (m : ℕ) := By m × Fin m × Fin m

def byRank : Comparator K (By m) (Rank m) m where
  value z := rank z.1 z.2
  code := by
    apply Build.limit
    · apply equal (f := fun z : Test m =>
        if z.1.1 z.2.2 < z.1.1 z.2.1 then true else
        if z.1.1 z.2.1 ≤ z.1.1 z.2.2 then
          if z.1.1 z.2.2 ≤ z.1.1 z.2.1 then prefer z.1.2 z.2.2 z.2.1 else false
        else false)
      · apply Build.cond
        · apply Build.seq (q := atom .lt) (f := fun z : Test m => (z.1.1 z.2.2,z.1.1 z.2.1)); scalar
        · exact atom .yes
        · apply Build.cond
          · scalar
          · apply Build.cond
            · scalar
            · apply Build.seq (q := preferCode)
                (f := fun z : Test m => (z.1.2,z.2.2,z.2.1)); scalar
            · exact atom .no
          · exact atom .no
      · rintro ⟨⟨w,h⟩,i,j⟩
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,rank_le]
        rcases lt_trichotomy (w i) (w j) with he|he|he
        · simp [he.not_gt,he.ne',he.not_ge]
        · simp [he,prefer_iff]
        · simp [he]
    · decide

structure Ranked (o : Perm m) (w : Wt m) (h : Height m) (P : Fin m → Prop) : Prop where
  ok : Ordering.Correct o
  sorted : ∀ i j, P i → P j → o.2 i ≤ o.2 j → rank w h i ≤ rank w h j

theorem ranked (hm : 0 < m) (w : Wt m) (h : Height m) (P : Fin m → Prop) :
    Ranked (arrange (byRank (K := K)) hm (w,h)) w h P := by
  let o := arrange (byRank (K := K)) hm (w,h)
  have hx : Ordering.Correct o := correct _ _ _
  refine ⟨hx,?_⟩
  intro i j _ _ he
  have hh : rank w h (o.1 (o.2 i)) ≤ rank w h (o.1 (o.2 j)) :=
    sorted (byRank (K := K)) hm (w,h) he
  rwa [hx.atIndex,hx.atIndex] at hh

variable {o : Perm m} {w w' : Wt m} {h h' : Height m} {P P' M : Fin m → Prop}

theorem Ranked.restrict (s : Ranked o w h P)
    (hs : ∀ i, P' i → P i ∧ w' i = w i ∧ h' i = h i) :
    Ranked o w' h' P' := by
  refine ⟨s.ok,fun i j hi hj ho => ?_⟩
  obtain ⟨hi,wi,ai⟩ := hs _ hi
  obtain ⟨hj,wj,aj⟩ := hs _ hj
  have ht := s.sorted i j hi hj ho
  simpa only [rank,priority,wi,wj,ai,aj] using ht

def filterPick (w : Wt m) (x : ℝ) : Option (Fin m) → Option (Fin m)
  | none => none
  | Option.some i => if x ≤ w i then Option.some i else none

theorem first_eq {i : Fin m} (hi : P i) (hb : ∀ j, P j → priority h j ≤ priority h i) :
    first h P = Option.some i := by
  cases hg : first h P with
  | none => exact False.elim (first_none hg i hi)
  | some j =>
    have ha := le_antisymm ((first_some hg).2 i hi) (hb _ (first_some hg).1)
    exact congrArg Option.some (congrArg (fun v : Lex (ℕ × Fin m) => (ofLex v).2) ha.symm)

theorem Ranked.result (s : Ranked o w h P) {q : ℝ} {i : Option (Fin m)}
    (hd : ∀ j, M j → P j ∧ w j ≤ q)
    (hb : Sketch.Best o.2 M i) :
    filterPick w q i = first h (fun j => M j ∧ w j = q) := by
  cases i with
  | none =>
    cases he : first h (fun j => M j ∧ w j = q) with
    | none => rfl
    | some j => exact False.elim (hb j (first_some he).1.1)
  | some i =>
    obtain ⟨hi,hu⟩ := hd _ hb.1
    have ht (j : Fin m) (hj : M j) := rank_le.mp (s.sorted i j hi (hd _ hj).1 (hb.2 j hj))
    simp only [filterPick]
    split
    · rename_i he
      apply Eq.symm
      apply first_eq ⟨hb.1,le_antisymm hu he⟩
      rintro j ⟨hj,hj'⟩
      exact ((ht j hj).resolve_left (by rw [hj']; exact hu.not_gt)).2
    · rename_i he
      cases hv : first h (fun j => M j ∧ w j = q) with
      | none => rfl
      | some j =>
        obtain ⟨hj,hj'⟩ := (first_some hv).1
        have hy := (ht j hj).elim le_of_lt (fun h => h.1.le)
        exact False.elim (he (hj' ▸ hy))

end WLMI.Layer
