import FastLDMI.Falcon.Enter

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Falcon
open Global.Finder Arms Polar Reef Crag Ibis Egret
noncomputable section
open Pulse Crane
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K] [DecidableEq K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {l : List U}
    {r : Fin l.length → U} {t : Crane.Plan S h l r}
    {M R : List (V l)} {c : Crown S h l M}
    {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}
    {o : Roster S h l} {b : Fringe S h l R}


def run (n : ℕ) (w₀ : Axis U) (k p : U) (S : Slots U) (B : Matrix U U K)
    (f : U → K) (h : U) (q : U → ℤ) (a : ℤ) (l : List U) := do
  let _ ← Heron.length l
  let D := w₀.sum (Quay.fin l.length)
  let z ← Heron.assemble w₀ D S h k p B q f
  enter w₀ D k p S f h q a n z

def pivot (w₀ : Axis U) (k : U) (f : U → K) :=
  Heron.first w₀.indices (fun i => do
    let u ← Pulse.read f i
    let b ← fzero u
    Pulse.neg b) k

def solve (n : ℕ) : Heavy.Solver U K := fun w₀ k S B f h q a => do
  let p ← pivot w₀ k f
  let l ← Heron.roster w₀ S h
  run n w₀ k p S B f h q a l

theorem pivot_ok (w₀ : Axis U) (k : U) (u : f ≠ 0) :
    (pivot w₀ k f).Ensures (fun i => f i ≠ 0) (3+w₀.len*28) := by
  let z (i : U) := do
    let u ← Pulse.read f i
    let b ← fzero u
    Pulse.neg b
  have t (i : U) : (z i).val ↔ f i ≠ 0 := by
    simp [z,neg_val,fzero,Pulse.read]
  obtain ⟨i,n⟩ := Function.ne_iff.mp u
  exact ⟨(t _).mp (Heron.first_ok (p:=z) (L:=w₀.indices) ⟨i,w₀.contains _,(t i).mpr n⟩),
    Heron.first_time _ k (p:=z) (n:=10) (fun i => by simp [z,fzero,Pulse.read,Pulse.neg,test_time])⟩

include w in
theorem run_ok (w₀ : Axis U) (k : U) (v : f p ≠ 0)
    (lim : 3*(Fintype.card U+1) ≤ 2^n) (o : Roster S h l) :
    (run n w₀ k p S B f h q a l).Ensures (Solution k S B f h q a (rate n))
      (6000*budget n*w₀.len*Heavy.side S h) := by
  let D := w₀.sum (Quay.fin l.length)
  obtain ⟨r,M,t,c,g⟩ := Heron.assembled (k:=k) (p:=p) (w:=w) o w₀ D
  have w₁ := enter_ok (k:=k) (w:=w) (c:=c) (t:=t) w₀ D v lim
  have w₂ := Pulse.fixed (q:=enter w₀ D k p S f h q a n)
    g (Heron.charge_setup (w:=w) o w₀ D k p) w₁
  refine (Pulse.after_time (q:=fun _ => Heron.assemble w₀ D S h k p B q f >>=
    enter w₀ D k p S f h q a n) (Heron.length_time l) w₂).mono ?_
  obtain ⟨x,y⟩ := time_bound (w:=w) w₀ n
  obtain ⟨a₀,b⟩ := bounds (w:=w) w₀
  have z := Nat.mul_le_mul_right (Heavy.side S h) (a₀.trans b)
  have := roster_bound o
  ring_nf at x y z ⊢
  omega

theorem solves (lim : 3*(Fintype.card U+1) ≤ 2^n) :
    Heavy.Solves (solve (U:=U) (K:=K) n) (rate n) := by
  intro w₀ k S B f h q a w
  obtain ⟨v,t⟩ := pivot_ok w₀ k w.source
  obtain ⟨o,g⟩ := Heron.roster_ok w₀ S h
  rw [← w₀.length_eq]
  have w₁ := Pulse.after_time (q:=run n w₀ k (pivot w₀ k f).val S B f h q a)
    g (run_ok (w:=w) w₀ k v lim o)
  refine (Pulse.after_time (q:=fun p => Heron.roster w₀ S h >>= run n w₀ k p S B f h q a)
    t w₁).mono ?_
  obtain ⟨x,y⟩ := time_bound (w:=w) w₀ n
  have u := Nat.mul_le_mul_left w₀.len (positive_side S h)
  unfold rate fee
  ring_nf at x y u ⊢;omega

end
end FastLDMI.Falcon
