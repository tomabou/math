import NR53.RouteVisit
import NR53.ShortestQuery

/-! The two remaining subproblems for a fast ordinary search.
A single shortest exchange and a repeated exchange in the short
range can be supplied independently. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {u v : Answer} {a : State F} {y : ℕ × Answer}
open Len

structure First (F : Type) [Field F] where
  run : State F → ℕ × Answer
  ok : ∀ a, Valid a → 0 < a.1.rows → Report a a.1.rows (run a)

def scale (a : State F) (d : ℕ) := size (cubefloor a.1.rows) d

structure Short (a : State F) (d : ℕ) : Prop where
  valid : Valid a
  pos : 0 < a.1.rows
  low : Floor a d
  hit : Hit a d
  three : 3 ≤ d
  many : 2 ≤ scale a d

def Filled (a : State F) (d : ℕ) (y : ℕ × Answer) :=
  Window a.1.matrix (pairsAt a.1 a.2) (unitsAt a.1 a.2) (pairsAt a.1 y.2)
    (unitsAt a.1 y.2) d y.1 ∧ y.1 ≤ scale a d ^ 2 ∧
    (scale a d ^ 2 ≤ y.1 ∨ Floor (a.1,y.2) (d+1))

structure Group (F : Type) [Field F] where
  run : State F → ℕ → ℕ × Answer
  ok : ∀ a d, Short a d → Filled a d (run a d)

variable (g : First F) (k : Group F)

theorem ready (v : Valid a) (p : 0 < a.1.rows) (t : Report a a.1.rows y)
    (h : y.1 ≤ a.1.rows) (e : y.1 ≠ 1) (s : 2 ≤ scale a y.1) :
    Short a y.1 := by
  obtain ⟨m,l⟩ := t.hit h
  have w := (m.length v).1
  exact ⟨v,p,t.lower,⟨_,_,m,l⟩,by omega,s⟩

theorem solo (v : Valid a) (t : Report a a.1.rows y) (h : y.1 ≤ a.1.rows)
    (s : ¬2 ≤ scale a y.1) :
    Offers (cubefloor a.1.rows) a.1 a.2 (y.1,1,y.2) := by
  have q : scale a y.1 = 1 := by have : 0 < scale a y.1 := size_pos _ _; omega
  obtain ⟨w,e⟩ := t.hit h
  have l := t.lower
  rw [← e] at l
  right
  refine ⟨?_,Or.inl (show scale a y.1 ^ 2 ≤ 1 by rw [q];decide)⟩
  change Window _ _ _ _ _ y.1 1
  rw [← e]
  exact Window.single v w l

theorem many (h : Filled a d y) : Offers (cubefloor a.1.rows) a.1 a.2 (d,y) := Or.inr ⟨h.1,h.2.2⟩

variable [DecidableEq F]

def ones (a : State F) := Greedy.answer a.1 a.2 (cubefloor a.1.rows) (cubefloor a.1.rows ^ 2)

theorem one (v : Valid a) (p : 0 < a.1.rows) (t : Report a a.1.rows y)
    (h : y.1 ≤ a.1.rows) (e : y.1 = 1) : Offers (cubefloor a.1.rows) a.1 a.2 (y.1,ones a) := by
  have z : Greedy.Result a.1 a.2 (cubefloor a.1.rows ^ 2) (ones a) :=
    Greedy.done v (cubic_pos p) (pow_pos (cubic_pos p) _)
  obtain ⟨m,l⟩ := t.hit h
  rcases z with ⟨_,_,z⟩|⟨w,_,r⟩
  · have k : 3 ≤ distance (pairsAt a.1 a.2) (pairsAt a.1 y.2) := z _ _ m
    change distance (pairsAt a.1 a.2) (pairsAt a.1 y.2) = y.1 at l
    omega
  rw [e]
  right
  refine ⟨w,?_⟩
  have u : size (cubefloor a.1.rows) 1 = cubefloor a.1.rows :=
    by rw [size,Nat.div_one,max_eq_right (cubic_pos p)]
  change size (cubefloor a.1.rows) 1 ^ 2 ≤ (ones a).1 ∨ _
  rw [u]
  exact r.imp (fun f => f.ge) (fun f K T w => (show 1+1 ≤ 3 from by decide).trans (f K T w))

end Route
end NR53.Ordinary
