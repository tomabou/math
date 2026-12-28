import GMP.Near.Micro.Index

/-!
# Linear scans with a fixed expression at each position
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit GMP.Near.Fixed

structure Scan {X Y : Type} (n : X → ℕ) (f : X → Y) where
  run : X → Run Y
  checked : Checked Bit (fun x => keep x (run x))
  value : ∀ x, (run x).1 = f x
  bound : ∃ C, ∀ x, (run x).2 ≤ C*(n x+1)

namespace Scan

variable {X Y S Z : Type} {n : X → ℕ} {f : X → Y} {g : X × Y → Z}

def fixed (n : X → ℕ) (p : Formula Bit f) : Scan n f where
  run := (Code.fixed n p).run
  checked := (Code.fixed n p).checked
  value := (Code.fixed n p).value
  bound := by
    obtain ⟨c,b⟩ := p.bounded
    refine ⟨c+1,?_⟩
    intro x
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    simp only [Code.fixed,Cost.bind,ret]
    have := b x
    omega

def cast {q : X → Y} (p : Scan n f) (eq : ∀ x, f x = q x) : Scan n q :=
  ⟨p.run,p.checked,fun x => (p.value x).trans (eq x),p.bound⟩

def map {r : Y → Z} (p : Scan n f) (v : Move Bit r) : Scan n (fun x => r (f x)) where
  run x := (r (p.run x).1,(p.run x).2)
  checked := checkedTrim p.checked v
  value x := congrArg r (p.value x)
  bound := p.bound

def stage (p : Scan n f) (q : Scan (fun z : X × Y => n z.1) g) :
    Scan n (fun x => (f x,g (x,f x))) where
  run := Fixed.stage p.run q.run
  checked := checkedStage p.checked q.checked
  value x := by simp only [Fixed.stage,Cost.bind,keep,p.value,q.value]
  bound := by
    obtain ⟨A,pa⟩ := p.bound
    obtain ⟨B,qb⟩ := q.bound
    refine ⟨A+B+1,?_⟩
    intro x
    have h := qb (x,f x)
    have b := pa x
    dsimp only at h
    simp only [Fixed.stage,Cost.bind,p.value,keep,Nat.add_mul,Nat.one_mul]
    omega

def bind (p : Scan n f) (q : Scan (fun z : X × Y => n z.1) g) :
    Scan n (fun x => g (x,f x)) :=
  (p.stage q).map .snd

def loop {s : X → S} {step : X × ℕ × S → S} (len : Formula Bit n)
    (seed : Formula Bit s) (tick : Formula Bit step) :
    Scan n (fun x => sweep (fun i y => step (x,i,y)) (s x) (n x)) where
  run := execute (Code.fixed n len).run (Code.fixed n seed).run
    (Code.fixed (fun u => n u.1) tick).run
  checked := checkedExecute (Code.fixed n len).checked (Code.fixed n seed).checked
    (Code.fixed (fun u => n u.1) tick).checked
  value x := by
    simp only [execute,Cost.bind,Code.value]
    exact loop_result _ _ _ _ (Code.fixed (fun u => n u.1) tick).value
  bound := by
    obtain ⟨A,left⟩ := len.bounded
    obtain ⟨B,init⟩ := seed.bounded
    obtain ⟨C,each⟩ := tick.bounded
    refine ⟨A+B+C+9,?_⟩
    intro x
    have h := left x
    have b := init x
    let use := Code.fixed (fun u => n u.1) tick
    let l := (Code.fixed n len).run x
    let t := (Code.fixed n seed).run x
    have cost : (Cost.loop l.1 (body use.run x) t.1).2 ≤ 1+l.1*(C+1+2) := by
      apply (loop_bound (fun _ _ => True) trivial ?_).2
      intro i _ y _
      have := each (x,i,y)
      exact ⟨trivial,by simp only [body,use,Code.fixed,Cost.bind,ret]; omega⟩
    simp only [execute,t,use,l,Code.fixed,Cost.bind,ret,len.value,seed.value,Nat.mul_succ] at cost ⊢
    rw [Nat.mul_comm (n x)] at cost
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    omega

end Scan
end GMP.Near.Micro
