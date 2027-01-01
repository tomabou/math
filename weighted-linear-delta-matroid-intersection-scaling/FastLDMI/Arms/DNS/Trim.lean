import FastLDMI.Arms.DNS.Disable
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Removing the smaller child of a split along the heavy path -/

namespace Seg
variable {C : Cells V} {f : V → Option V} {L R T : Seg V}
    {l u' v' : List V} [DecidableEq K]

open Coordinates

def trim (B : Matrix V V K) (l : List V) : List V → Seg V → Measured (Seg V)
  | [],T => ⟨T,steps [.read,.jump,.read,.write]⟩
  | x :: q,T =>
    let a := seek x l
    let b := T.disable B l a.result
    let r := trim B l q b.result
    ⟨r.result,a.time+b.time+r.time+steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.write]⟩

structure Trimmed (B : Matrix V V K) (l : List V) (n k : ℕ)
    (T : Seg V) (u' : List V) (p : Measured (Seg V)) : Prop where
  ready : Ready B l.toFinset n p.result
  cover : p.result.cover = l
  live : p.result.live = T.live \ u'.toFinset
  pot : p.result.pot l.toFinset k = T.pot l.toFinset k
  time : p.time ≤ 4 + tariff l.length*(n+2)*u'.length

theorem Ready.trim (k : ℕ) (p : Ready B l.toFinset n T) (e : T.cover = l)
    (h : ∀ x ∈ u', x ∈ l) : Trimmed B l n k T u' (T.trim B l u') := by
  induction u' generalizing T with
  | nil => exact ⟨p,e,by simp [Seg.trim],rfl,by simp [Seg.trim,steps]⟩
  | cons x q ih =>
    rw [Seg.trim,seek_result]
    have a := p.disable k (x := x) (by rw [e];exact h x List.mem_cons_self)
    rw [e] at a
    have r := ih a.ready (a.cover.trans e) (fun y w => h y (List.mem_cons_of_mem _ w))
    refine ⟨r.ready,r.cover,?_,r.pot.trans a.pot,?_⟩
    · dsimp only
      rw [r.live,a.live]
      ext y
      simp only [mem_sdiff,mem_erase,List.mem_toFinset,List.mem_cons]
      tauto
    have w := a.time
    have v := r.time
    have y := seek_time x l
    dsimp only
    rw [List.length_cons,Nat.mul_succ]
    have z : tariff l.length*(n+2) = tariff l.length*(n+1)+tariff l.length := Nat.mul_succ _ _
    simp only [steps,List.length_cons,List.length_nil]
    unfold tariff at *
    omega

end Seg

end FastLDMI.Arms.DNS
