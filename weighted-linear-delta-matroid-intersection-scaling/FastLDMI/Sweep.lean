import FastLDMI.Sweep.Main

/-!
# P4 and full fan schedules

The geometry may use an enclosing interval for each update. When no
interval information is available the full range is a valid choice.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
open LDMI

def fans (rho : Rect K k n) (scope : Zones k n) : Scheme K k n :=
  ⟨rho,scope,fun _ => false⟩

omit [Field K] in
theorem no_exceptions (rho : Rect K k n) (scope : Zones k n) :
    (fans rho scope).exceptions = 0 := by simp [Scheme.exceptions,fans,mask]

theorem supported (rho : Rect K k n) (scope : Zones k n)
    (c : Zones.Convex scope) (b : Zones.Bounded scope H)
    (v : Zones.Support scope rho) : (fans rho scope).Good H := by
  refine ⟨c,b,?_⟩
  simpa [Scheme.narrow,fans] using v

def full (k n : ℕ) : Zones k n := fun _ _ => true

theorem universal (rho : Rect K k n) (cap : k ≤ n) : (fans rho (full k n)).Good n := by
  apply supported
  · exact fun _ _ _ _ _ _ _ _ => rfl
  · exact fun _ => (card_le_univ _).trans ((Fintype.card_fin _).le.trans cap)
  · exact fun _ _ _ => rfl

/-- All non-exceptional changes, including the unstructured case with
zone = full k n and H = n. -/
theorem p4 (z : Regime d ε C H n u M)
    (rho : Rect K k n) (zone scope : Zones k n) (g : (fans rho zone).Good H)
    (cap : k ≤ n) (q : Fin k → Fin n) (A : Sq K n) :
    Correct (fans rho zone) q scope A (run d H (fans rho zone) q scope A).value ∧
    (run d H (fans rho zone) q scope A).cost ≤ charge C ε n * n^2 * u := by
  have h := bulk z g cap q scope A
  rw [no_exceptions,Nat.mul_zero,Nat.add_zero,
    show charge C ε n*n*(n*u) = charge C ε n*n^2*u by ring] at h
  exact h


/-- Allocate the flag vector and the full support mask, set H=n and
execute the dense P4 invocation. -/
def allFans (d : Bank) (rho : Rect K k n) (q : Fin k → Fin n) (scope : Zones k n)
    (A : Sq K n) : Result (Tables K k n) :=
  let b := tabulate (Bound.given k) fun _ => (⟨false,1⟩ : Result Bool)
  let c := tabulate (Bound.given k) fun _ =>
    tabulate (Bound.given n) fun _ => (⟨true,1⟩ : Result Bool)
  let z := run d n ⟨rho,c.value,b.value⟩ q scope A
  ⟨z.value,1+b.cost+1+c.cost+3+1+z.cost⟩

theorem all_fans (g : Bank.Performance d ε C) (eps : 0 ≤ ε)
    (pos : 0 < n) (cap : k ≤ n) (cover : n ≤ u^4)
    (rho : Rect K k n) (q : Fin k → Fin n) (scope : Zones k n) (A : Sq K n) :
    Correct (fans rho (full k n)) q scope A (allFans d rho q scope A).value ∧
    (allFans d rho q scope A).cost ≤ (charge C ε n + 40)*n^2*u := by
  have pu : 0 < u := by by_contra! y; simp [show u = 0 by omega] at cover; omega
  have z : Regime d ε C n n u 0 := ⟨g,eps,pos,pu,Or.inr cover,Or.inr cover⟩
  obtain ⟨t,b⟩ := p4 z rho _ scope (universal _ cap) cap q A
  simp only [allFans,tabulate_uniform]
  refine ⟨t,?_⟩
  change 1 + loopCost k 1 + 1 + loopCost k (loopCost n 1) + 3 + 1 +
    (run d n (fans rho (full k n)) q scope A).cost ≤ _
  have l : 1 + loopCost k 1 + 1 + loopCost k (loopCost n 1) + 3 + 1 ≤ 40*n^2 := by
    unfold loopCost; nlinarith
  have r := l.trans (Nat.le_mul_of_pos_right _ pu)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end
end FastLDMI.Sweep
