import FastLDMI.Arms.DNS.Halves
import FastLDMI.Arms.DNS.Segments
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Building the balanced row-comparison index -/

namespace Seg
variable {C : Cells V} {f : V → Option V} {L R T : Seg V}
    {l u' v' : List V} [DecidableEq K]


def bud (x : V) (l : List V) : Measured (Seg V) :=
  ⟨.leaf (l.headD x) true,steps [.read,.jump,.read,.read,.jump,.read,.write,.write,.write]⟩

def rootFee := steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.read,
    .jump,.read,.read,.read,.jump,.read,.jump,.read,.read,.read,.jump,.read,
    .read,.write,.write,.write,.write,.write,.write,.write]

def prepare (B : Matrix V V K) (l : List V) (x : V) : ℕ → List V → Measured (Seg V)
  | 0,r => bud x r
  | n+1,r =>
    if 1 < r.length then
      let p := bisect r r
      let a := prepare B l x n p.result.1
      let b := prepare B l x n p.result.2
      let w := fill B l a.result b.result
      let c := Cells.base l
      ⟨.fork p.result.1.length c.result w.result a.result b.result,
        p.time+a.time+b.time+w.time+c.time+rootFee⟩
    else bud x r

def tariff (m : ℕ) := 100*(m+1)

structure Prepared (B : Matrix V V K) (l : List V) (n : ℕ) (r : List V)
    (X : Measured (Seg V)) : Prop where
  ready : Ready B l.toFinset n X.result
  cover : X.result.cover = r
  live : X.result.live = r.toFinset
  time : X.time+tariff l.length ≤ 2*tariff l.length*r.length

omit [DecidableEq K] in
theorem bud_ok (B : Matrix V V K) (l : List V) (x : V) (n : ℕ) (r : List V)
    (a : 0 < r.length) (b : r.length ≤ 1) : Prepared B l n r (bud x r) := by
  cases r with
  | nil => contradiction
  | cons y r =>
    cases r with
    | cons => simp at b
    | nil =>
      exact ⟨.leaf _ _ _,rfl,by simp [bud,Seg.live],by simp [bud,tariff,steps];omega⟩

theorem prepare_ok (B : Matrix V V K) (l : List V) (x : V) (n : ℕ) (r : List V)
    (a : 0 < r.length) (b : r.length ≤ 2^n) (e : r.length ≤ l.length) (d : r.Nodup) :
    Prepared B l n r (prepare B l x n r) := by
  induction n generalizing r with
  | zero => exact bud_ok B l x _ r a (by simpa using b)
  | succ n ih =>
    rw [prepare]
    by_cases w : 1 < r.length
    · rw [if_pos w]
      let p := bisect r r
      have q : Halves r n p.result := halves w b
      have h := congrArg List.length q.split
      rw [List.length_append] at h
      have z : (p.result.1 ++ p.result.2).Nodup := q.split.symm ▸ d
      have u := ih _ q.left q.left_le (by omega) (List.nodup_append.mp z).1
      have v := ih _ q.right q.right_le (by omega) (List.nodup_append.mp z).2.1
      refine ⟨.fork u.ready v.ready (by rw [u.cover]) (by rw [u.cover,v.cover];exact z)
        (Cells.base_valid _ _ _) (u.ready.fill v.ready rfl),?_,?_,?_⟩
      · change (_ : Seg V).cover = _
        rw [cover,u.cover,v.cover]
        exact q.split
      · rw [Seg.live,u.live,v.live]
        rw [← List.toFinset_append]
        exact congrArg List.toFinset q.split
      have c := Cells.base_time l
      have t := fill_time B l (prepare B l x n p.result.1).result
        (prepare B l x n p.result.2).result
      have g : p.time ≤ 7+10*r.length := bisect_time _ _
      have j := Nat.add_le_add u.time v.time
      rw [← mul_add,h] at j
      have o : p.time+(fill B l (prepare B l x n p.result.1).result
          (prepare B l x n p.result.2).result).time+(Cells.base l).time+rootFee ≤ tariff l.length := by
        unfold tariff
        rw [show rootFee = 30 by rfl]
        omega
      dsimp only
      unfold p at *
      omega
    rw [if_neg w]
    exact bud_ok B l x _ r a (le_of_not_gt w)

end Seg

end FastLDMI.Arms.DNS
