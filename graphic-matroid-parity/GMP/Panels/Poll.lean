import GMP.Panels.Ascending
import GMP.Panels.Retire

/-!
# Inspecting the pending colors of a pivot family

A result with tag zero is empty, tag one names a pending
representative and its color, and tag two certifies a split.
A split uses no support-color impact. The individual copies will
be removed in the subsequent availability pass.
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Finset

abbrev Sample := ℕ × ℕ × ℕ

def blank : Sample := (0,0,0)
def many : Sample := (2,0,0)

def includeRow (z : Sample × ℕ × Bool × ℕ) : Run Sample :=
  let a := z.1
  let x := z.2.1
  let c := z.2.2.2
  branch (ret z.2.2.1)
    (fun _ => branch (Cost.eq a.1 0)
      (fun _ => ret (1,x,c))
      (fun _ => branch (Cost.eq a.2.2 c) (fun _ => ret a) (fun _ => ret many)))
    (fun _ => ret a)

theorem includeRow_expr : Expr Bit includeRow := by certify_cost

theorem includeRow_le (z : Sample × ℕ × Bool × ℕ) : (includeRow z).2 ≤ 5 := by
  cases hz : z.2.2.1 <;> by_cases e : z.1.1 = 0 <;> by_cases g : z.1.2.2 = z.2.2.2 <;>
    simp [includeRow,branch,ret,Cost.eq,hz,e,g]

variable {n : ℕ} {u v : Front (Fin n)} {U V : Finset (Fin n)}
  {x y : Fin n} {z : Sample}

inductive Poll (u : Front (Fin n)) (U : Finset (Fin n)) : Sample → Prop where
  | empty (off : ∀ a ∈ U, u.keep a ≠ true) : Poll u U blank
  | one (x : Fin n) (mem : x ∈ U) (keep : u.keep x = true)
      (same : ∀ a ∈ U, u.keep a = true → u.tint a = u.tint x) :
      Poll u U (1,x.val,(u.tint x).val)
  | split (a b : Fin n) (l : a ∈ U) (r : b ∈ U) (ka : u.keep a = true)
      (kb : u.keep b = true) (diff : u.tint a ≠ u.tint b) : Poll u U many

namespace Poll

theorem start (u : Front (Fin n)) : Poll u ∅ blank := .empty (by simp)

theorem transfer (h : Poll u U z) (keep : ∀ a ∈ U, v.keep a = u.keep a)
    (same : v.tint = u.tint) : Poll v U z := by
  cases h with
  | empty off => exact .empty (fun a ha => by rw [keep a ha]; exact off a ha)
  | one i mem hi all =>
    rw [← same]
    exact .one i mem ((keep i mem).trans hi)
      (fun a ha ka => by rw [same]; exact all a ha ((keep a ha).symm.trans ka))
  | split a b l r ka kb diff =>
    exact .split a b l r ((keep _ l).trans ka) ((keep _ r).trans kb) (by rwa [same])

theorem skip (h : Poll u U z) (off : u.keep x ≠ true) : Poll u (insert x U) z := by
  cases h with
  | empty empty => exact .empty (by simpa only [forall_mem_insert] using And.intro off empty)
  | one i mem hi same =>
    apply Poll.one i (mem_insert_of_mem mem) hi
    intro a ha ka
    exact same a ((mem_insert.mp ha).resolve_left (by rintro rfl; contradiction)) ka
  | split a b l r ka kb ne =>
    exact .split a b (mem_insert_of_mem l) (mem_insert_of_mem r) ka kb ne

theorem includeRow (h : Poll u U z) (x : Fin n) :
    Poll u (insert x U) (Commit.includeRow (z,x.val,u.keep x,(u.tint x).val)).1 := by
  cases e : u.keep x with
  | false =>
    simp only [Commit.includeRow,branch,ret,Bool.false_eq_true,ite_false]
    exact h.skip (by simp [e])
  | true =>
    cases h with
    | empty off =>
      simp [Commit.includeRow,blank,branch,ret,Cost.eq]
      refine .one x (mem_insert_self _ _) e ?_
      intro a ha ka
      exact congrArg _ ((mem_insert.mp ha).resolve_right (fun m => off a m ka))
    | one i mem ki same =>
      by_cases eq : u.tint i = u.tint x
      · simp [Commit.includeRow,branch,ret,Cost.eq,← eq]
        refine .one i (mem_insert_of_mem mem) ki ?_
        intro a ha ka
        rcases mem_insert.mp ha with rfl|m
        · exact eq.symm
        · exact same a m ka
      · simp [Commit.includeRow,branch,ret,Cost.eq,Fin.val_inj,eq]
        exact .split i x (mem_insert_of_mem mem) (mem_insert_self _ _) ki e eq
    | split a b l r ka kb ne =>
      have stable : (Commit.includeRow (many,x.val,true,(u.tint x).val)).1 = many := by
        have const (q : Run Bool) : (branch q (fun _ => ret many) (fun _ => ret many)).1 = many := by
          cases e : q.1 <;> simp [branch,ret,e]
        exact const (Cost.eq 0 (u.tint x).val)
      rw [stable]
      exact .split a b (mem_insert_of_mem l) (mem_insert_of_mem r) ka kb ne

end Poll
end GMP.Panels.Commit
