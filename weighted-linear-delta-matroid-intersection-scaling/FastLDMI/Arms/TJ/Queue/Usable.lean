import FastLDMI.Arms.TJ.Queue.Table

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

variable {F : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

namespace Table

theorem injective (p : Table h B s l C v z L J T π H W F)
    (d : Axis V) : Function.Injective (F.testMap s) := by
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.mpr (fun x y => ?_)
  have k : F.silent (TF.Book.pad s x) := fun i =>
    congrFun (LinearMap.mem_ker.mp y) i
  have q := p.miss d _ k
  change x = 0
  ext i
  simpa [TF.Book.pad,i.property] using q i i.property

theorem dim (p : Table h B s l C v z L J T π H W F)
    (d : Axis V) : W.length = s.card := by
  have n := LinearMap.finrank_le_finrank_of_injective (p.injective d)
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_fin] at n
  exact le_antisymm (p.report.length.trans_eq p.plan.dim) n

theorem usable (p : Table h B s l C v z L J T π H W F)
    (d : Axis V) (i : Fin W.length) : ∃ r, F.starts r i := by
  have w : Module.finrank K (↥s → K) = Module.finrank K (Fin W.length → K) := by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_fin,p.dim d]
  obtain ⟨x,q⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank w).mp
    (p.injective d) (Star.unitVec K i)
  have y : ∀ j, TF.Book.pad s x ⬝ᵥ F.arm j = Star.unitVec K i j := fun j => congrFun q j
  exact ⟨TF.Book.pad s x,fun j t => by simp [y,t.ne],by simp [y]⟩

theorem wins (p : Table h B s l C v z L J T π H W F)
    (d : Axis V) (a : F.starts r e)
    (q : Replay (symbols (feed π J H)) (W.get e).2.stack ∅ 0 S n) :
    ∃ b i, S = bundle b (pull S) ∧ (W.get e).1.2 = Lane.pos i ∧
      Wins h B s l C r (π b) (TF.decode z (pull S) i) ∧
      (∃ D, Virtual B v L (insert i (pull S)) D) ∧ n ≤ S.card := by
  obtain ⟨w,g,m⟩ := p.report.first _ _ (p.lead a) _ _ q
  obtain ⟨b,i,t,u,x,y⟩ := p.plan.first d w g
  exact ⟨b,i,t,u,x,y,m⟩

end Table

end Queue

end
end FastLDMI.Arms.TJ
