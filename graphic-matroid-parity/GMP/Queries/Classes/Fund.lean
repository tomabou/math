import GMP.Queries.Classes.Make

/-!
# A budget for the entire expansion of one slot

Every prefix is legal, including during an erasure. Credit released
by one registration may be used by a subsequent registration.
-/

namespace GMP.Queries.Classes

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item)

variable {R S : Type} {n m b c k : ℕ} {x : Row ℕ} {d : Duo R}
  {p : Handler (Row (Item R)) S} {A : Account (Row (Item R)) S}
  {f : Bool} {s : S} {v y : Multiset (Row (Item R))}

theorem run_loop (paid : Funded p (Legal m) A c) (start : A s v k)
    (a : Legal m v) (u : Legal m y) (t : Toggled f (batch b d x n) v y)
    (len : n ≤ 2*b) :
    let r := loop n (fun i => frame (step p i)) (2*b,(f,b,d,x),s)
    r.1.1 = 2*b ∧ r.1.2.1 = (f,b,d,x) ∧
    ∃ j, A r.1.2.2 y j ∧ r.2+j ≤ 1+n*(32+4*b+c)+k := by
  induction n generalizing y with
  | zero =>
    have e : y = v := by cases f <;> simpa [Toggled,batch,eq_comm] using t
    subst y
    exact ⟨rfl,rfl,k,start,by simp [loop,loopFrom]⟩
  | succ n ih =>
    rw [batch_succ] at t
    obtain ⟨w,e,one,l⟩ := t.split a u paid.smaller
    have last : Toggle (f,send b d x n) w y := by
      cases f <;> simpa [Toggled,Toggle] using one
    obtain ⟨l₁,l₂,i,now,time⟩ := ih l e (by omega)
    obtain ⟨j,next,pay⟩ := paid.change now l u last
    rw [loop_succ]
    simp only [frame,step,Cost.bind,l₁,l₂,make_eq]
    refine ⟨True.intro,True.intro,j,next,?_⟩
    rw [Nat.succ_mul n]
    omega

def tariff (b c : ℕ) := 3+(2*b)*(32+4*b+c)

theorem run (paid : Funded p (Legal m) A c) (start : A s v k)
    (a : Legal m v) (u : Legal m y) (t : Toggled f (batch b d x (2*b)) v y) :
    let r := Classes.apply p ((f,b,d,x),s)
    ∃ j, A r.1 y j ∧ r.2+j ≤ tariff b c+k := by
  obtain ⟨_,_,j,endState,cost⟩ := run_loop paid start a u t le_rfl
  simp only [Classes.apply,Cost.bind,Cost.mul,tariff]
  exact ⟨j,endState,by omega⟩

end GMP.Queries.Classes
