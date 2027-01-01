import FastLDMI.Odd.Group.Run
import FastLDMI.Odd.Labels

/-!
# Simultaneous P3 kernels and rows on an arbitrary laminar family

The input need not be sorted by support size. The preprocessing
sorts by cardinality, the grouped solver handles the chain cover,
and the output restores the original request order.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

variable {u N : ℕ} {gk : Kernels} {ε S T D₁ C : ℝ}
open Group Scaling

def keyRun (S : Fin p → Flags d) (i : Fin p) : Result (Fin (d+1)) :=
  let c := cardinal (S i)
  ⟨⟨c.value,by unfold c; rw [cardinal_eq]; exact (key S i).isLt⟩,2+1+c.cost⟩

def keysRun (S : Fin p → Flags d) := tabulate (Bound.given p) (keyRun S)
def keysPrice (d p : ℕ) := loopCost p (3+loopCost d 4)

theorem keys_eq (S : Fin p → Flags d) : keysRun S = ⟨key S,keysPrice d p⟩ := by
  have e : keyRun S = fun i => ⟨key S i,3+loopCost d 4⟩ := by
    funext i
    simp only [keyRun,cardinal_eq]; rfl
  rw [keysRun,e,tabulate_uniform]; rfl

def restoreOrder (r : Fin p → Fin p) (Y : Rect K p d) : Result (Rect K p d) :=
  let z := tabulate (Bound.given p) fun i => tabulate (Bound.given d) fun j =>
    ⟨Y (r i) j,2+5⟩
  ⟨of z.value,z.cost⟩

omit [Field K] in
theorem restoreOrder_eq (r : Fin p → Fin p) (Y : Rect K p d) :
    restoreOrder r Y = ⟨Y.submatrix r id,rowsCost p d 7⟩ := by
  simp only [restoreOrder,tabulate_uniform]; rfl

variable [DecidableEq K]

def forest (s : Seed) (bank : Bank) (P : Problem K d p) : Result (Rect K p d) :=
  let k := keysRun P.sets
  let v := TimeSplit.permute k.value
  let t := gatherSlice P v.value.1
  let x := grouped s bank t.value
  let y := restoreOrder v.value.2 x.value
  ⟨y.value,1+k.cost+1+v.cost+2+t.cost+1+x.cost+2+y.cost⟩

def forestPrice (α N u M d p r : ℕ) := 1024*N*(p+1)+work α N u M d p r

theorem Group.Rule.forest {M α : ℕ} (h : Rule s bank K N u M α) (t : Family P)
    (a : p ≤ N) (f : d+2 ≤ N) (U : Finset (Fin d)) (s₀ : ∀ i, mask (P.sets i) ⊆ U) :
    P.Gives (forest s bank P).value ∧
    (forest s bank P).cost ≤ forestPrice α N u M d p U.card := by
  let v := TimeSplit.permute (key P.sets)
  obtain ⟨e,j,k⟩ := TimeSplit.permute_spec (key P.sets)
  have m : Monotone (key P.sets ∘ v.value.1) := by
    unfold v; rw [e]; exact TimeSplit.monotone _
  obtain ⟨x,y⟩ := h.run (t.sort m) a f U (fun i => s₀ _)
  have z : 1+keysPrice d p+1+v.cost+2+gatherPrice d p+1+2+rowsCost p d 7 ≤
      512*N*(p+1) := by
    change v.cost ≤ 50*(p+1)^2 at k
    unfold keysPrice gatherPrice rowsCost loopCost
    nlinarith
  simp only [Odd.forest,keys_eq,gatherSlice_eq,restoreOrder_eq]
  refine ⟨recover_order x j,?_⟩
  change 1+keysPrice d p+1+v.cost+2+gatherPrice d p+1+
    (grouped s bank (P.slice v.value.1)).cost+2+rowsCost p d 7 ≤ _
  unfold forestPrice
  rw [show 1024*N*(p+1) = 2*(512*N*(p+1)) by ring]
  omega

end
end FastLDMI.Odd
