import FastLDMI.Blocking.Pipe.Tier.Broadcast

/-! The same counted update, with optional retrospective reconciliation. -/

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



namespace Front
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

variable {u₀ : Physical N K} {i₀ i₁ : Fin N}
    {tail : Wall.Data ℓ N K} {xs ys zs : List (Physical.Stroke N K)}
    {ix : List (Fin N)}

def deliver (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h a b : ℕ)
    (sheet : Sheet N) (R S : Finset (Fin N)) (pkt : Physical.Packet K N) :=
  let y := broadcast sheet R S pkt
  let z := retable l x h y.value a b
  Result.mk z.value (callWith 4+y.cost+callWith 6+z.cost+produce 1)

theorem delivered (e : 0 < N) (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (v : a ≤ b) (w : b ≤ N) (sheet : Sheet N) (R S : Finset (Fin N))
    (pkt : Physical.Packet K N) :
    (deliver l x h a b sheet R S pkt).value =
      (retable l x h (bundleOf sheet R S pkt) a b).value ∧
    (deliver l x h a b sheet R S pkt).cost ≤ 1500*N*((h+pkt.size+1)*(b-a+1)) := by
  obtain ⟨y,c⟩ := sent e sheet R S pkt
  have p := retable_cost e l x h (bundleOf sheet R S pkt) v w
  rw [bundleOf_size] at p
  simp only [deliver,y,callWith,fields,sendArgs,fetch1,produce,store1,pass1,returnArgs]
  refine ⟨trivial,?_⟩
  ring_nf at c p ⊢
  omega

theorem dispatch (e : 0 < N) (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K)
    (sheet : Sheet N) (R S : Finset (Fin N)) (pkt : Physical.Packet K N) :
    (deliver l x 0 0 0 sheet R S pkt).value = lift x (bundleOf sheet R S pkt) ∧
    (deliver l x 0 0 0 sheet R S pkt).cost ≤ 1500*N*(pkt.size+1) := by
  obtain ⟨y,c⟩ := delivered e l x 0 le_rfl (Nat.zero_le N) sheet R S pkt
  simpa only [empty_charges _ _ _ (Nat.zero_le N),zero_add,Nat.sub_self,mul_one] using
    (And.intro y c)


end Front

end
end FastLDMI.Blocking.Tree.Tier
