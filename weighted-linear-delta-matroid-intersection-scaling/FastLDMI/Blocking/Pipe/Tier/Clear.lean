import FastLDMI.Blocking.Pipe.Tier.ProjectionRate

/-! Paying out the current epoch preserves all residual and future interactions. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}



namespace Shadow
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

variable {u₀ : Physical N K} {i₀ i₁ : Fin N}
    {tail : Wall.Data ℓ N K} {xs ys zs : List (Physical.Stroke N K)}
    {ix : List (Fin N)}

open Front Rewind
variable {i j : Fin N} {v₀ : Fin N → K}

theorem cleared (v : Permit θ N q C) (u : Exact l x h a b sheet R S (top h u₀))
    (r : a ≤ b) (w : b ≤ N) (e : h ≤ u₀.table.pending.length) (hn : h ≤ N)
    (d : Wall.height x n) (zn : z ≤ n) :
    Wall.height (clear θ l z h a b x sheet R S u₀).value n ∧
    ∀ j ∈ R \ S, ∀ i, i ∈ R ∨ b ≤ i.val → l.block i = l.block j →
      Wall.cell l (clear θ l z h a b x sheet R S u₀).value j i = Wall.cell l x j i := by
  simp only [clear,(chopped ..).1]
  split
  · exact ⟨d,fun _ _ _ _ _ => rfl⟩
  · rename_i y
    have t := top_size e
    have p := bottom_size (h:=h) (x:=x) (p:=n)
      (fun j => by simp only [bottom,List.length_drop];exact (Nat.sub_le ..).trans (d j)) l a b
    obtain ⟨s,o⟩ := projected (xs:=top h u₀) v (by omega) (by omega) p l sheet R S a z
    refine ⟨fun j => (s j).trans zn,fun j hj i hi k => ?_⟩
    exact (o j i k (u.upper i)).trans (u.realize r w hi hj)

theorem clear_cost (v : Permit θ N q C) (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K)
    (r : a ≤ b) (w : b ≤ N) (e : h ≤ u₀.table.pending.length) (hn : h ≤ N)
    (d : Wall.height x n) (g : n*n ≤ L + N*q*(2*z+1))
    (sheet : Sheet N) (R S : Finset (Fin N)) :
    (clear θ l z h a b x sheet R S u₀).cost +
      Wall.capital (2*C) N q (clear θ l z h a b x sheet R S u₀).value ≤
    Wall.capital (2*C) N q (bottom x h) + 2000*C*(ℓ*L) + 9500*C*(N*q*h) +
      1500*N*((h+1)*(b-a+1)) := by
  have np := v.positive
  obtain ⟨eq,t⟩ := chopped h u₀.table.pending
  by_cases y : h=0
  · subst h
    have m : bottom x 0 = x := by simp [bottom]
    simp only [clear,m,if_true,test1,fetch1,produce,fields,store1,returnArgs,pass1]
    ring_nf;omega
  have p := bottom_size (h:=h) (x:=x) (p:=n)
    (fun j => by simp only [bottom,List.length_drop];exact (Nat.sub_le ..).trans (d j)) l a b
  have u := top_size e
  have f := projection_cost (xs:=top h u₀) v (by omega) (by omega) p g l sheet R S a
  rw [u,bottom_cap] at f
  have c := retable_cost np l x h [] r w
  simp only [List.length_nil,add_zero] at c
  simp only [clear,if_neg y,eq,callWith,fields,sendArgs,pass1,fetch1,produce,store1,returnArgs,
    formNode,storeFields,test1,top] at f ⊢
  ring_nf at c f ⊢
  omega


end Shadow

end
end FastLDMI.Blocking.Tree.Tier
