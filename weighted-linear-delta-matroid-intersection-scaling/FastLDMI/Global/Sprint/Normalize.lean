import FastLDMI.Global.Sprint.Retouch

/-! # Renormalizing precisely the two exposed levels -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

open Pulse

variable [DecidableEq K]

def patches (γ ε : ℝ) (N l : ℕ) := Layering.allowance l 2 (Flight.tariff γ ε N)

theorem orient_ok (f : Flight.Fleet β ε γ) (u : 0 < v.len) (r : v.len ≤ N)
    (t : Arbor.Forest Q All x X) (h : Alt Q.mat) (q : Loose n 2 x) :
    let w := orient v β x
    (∃ A, Layering.Exposed v (Tier.plain Q) .empty univ n 2 2
      (Flight.tariff γ ε N) x w.value A) ∧ w.cost ≤ patches γ ε N v.len := by
  obtain ⟨M,g,_⟩ := Tier.enter t h
  have k := Flight.Fits f r (d:=2) (by omega)
  rw [show Numeric.Dispatch.root 2 = 2 by norm_num [Numeric.Dispatch.root]] at k
  have e : Tier.Sectional.Closed x.m (· ∈ (univ : Finset V)) :=
    fun {_ _} _ => iff_of_true (mem_univ _) (mem_univ _)
  exact Layering.orient_ok k g e q (by decide)

structure Reoriented (n : ℕ) (Q : Arbor.Input V K) (x : Store V K)
    (Y : Matrix V V K) (s : Pair V K) : Prop where
  normal : Tier.Normal n .empty All s.1
  shaped : ∃ H, Reshape (Tier.plain Q) .empty (· ∈ (univ : Finset V)) x s.1 H ∧
    s.2 = Table.inBasis H Y

theorem reoriented {t : Layering.View V K} (a : Layering.Exposed v (Tier.plain Q) .empty univ n 2 2 j x t H)
    (Y : Matrix V V K) :
    Reoriented n Q x Y (t.tree,(act v t.act Y).val) := by
  have e := act_ok v (H:=H) (n:=Layering.allowance v.len 2 j) a.capsule Y
  exact ⟨Canopy.normal a.deep,H,a.shape,e.1⟩

theorem retouch_ok (f : Flight.Fleet β ε γ) (u : 0 < v.len) (r : v.len ≤ N)
    (t : Arbor.Forest Q All x X) (h : Alt Q.mat) (q : Loose n 2 x) (Y : Matrix V V K) :
    (retouch v β (x,Y)).Ensures (Reoriented n Q x Y)
      (payment (patches γ ε N v.len) v.len) := by
  obtain ⟨⟨A,a⟩,b⟩ := orient_ok f u r t h q
  obtain ⟨c,d⟩ := act_ok v (H:=A) (n:=patches γ ε N v.len) a.capsule Y
  have e := reorient_time v β x
  refine ⟨?_,?_⟩
  · simp only [retouch,bind_val,Pulse.fst,Pulse.snd,ref_val,reorient_val,Pulse.join]
    exact reoriented a Y
  simp only [retouch,bind_time,bind_val,Pulse.fst,Pulse.snd,ref_time,ref_val,
    reorient_val,Pulse.join,payment]
  omega

theorem patches_le (r : n ≤ N) (γ ε : ℝ) :
    payment (patches γ ε N n) n ≤
      (20000*Gliding.Weak.fare γ ε N+8000000)*(N+1)^2 := by
  have a := Gliding.Weak.dominates γ ε N
  have b : Flight.tariff γ ε N ≤ Gliding.Weak.fare γ ε N := by
    unfold Flight.rate Flight.price Flight.stamp at a
    omega
  have t : patches γ ε N n ≤ 2048*((Gliding.Weak.fare γ ε N+600)*(N+1)^2*2) := by
    unfold patches Layering.allowance
    gcongr
  have x : n*(8+n*11) ≤ N*(8+N*11) := by gcongr
  unfold payment pay
  have k := Nat.zero_le (Gliding.Weak.fare γ ε N*(N+1)^2)
  nlinarith

end
end FastLDMI.Global.Sprint
