import FastLDMI.Blocking.Pipe.Tree.Recover

/-! Strong recovery bound proportional only to touched groups beyond the linear slot scan. -/

namespace FastLDMI.Blocking.Tree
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

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

theorem job_length (r : List (RequestArm N K)) : r.length ≤ jobSize r := by
  simpa using mass_length (r.map RequestArm.group)

theorem recover_time (h : mass ll ≤ N) (u v i j : Fin N)
    (w : xs.length ≤ N*(demands P ll).length)
    (m : t ≤ collectRate k N * jobSize (demands P ll) + 10) :
    recoverCost ll P u v i j xs t ≤ recoveryRate k N * (1+jobSize (demands P ll)) := by
  have z := roster_time P ll
  have y := writeSet_time (u::v::i::j::xs)
  simp only [List.length_cons] at y
  have q := Nat.mul_le_mul_left N (job_length (demands P ll))
  unfold recoveryRate
  rw [add_mul,mul_add, mul_one]
  unfold recoverCost maskCost₀
  have v : 500 * (N+1) * (1+jobSize (demands P ll)) =
      500 * N + 500 + 500 * (N*jobSize (demands P ll)) + 500*jobSize (demands P ll) := by ring
  rw [v]
  scalar_charges

theorem Drawn.recovered (a : Drawn g A S ll X u v F l₀ r₀ P i j)
    (d : Stock g A B k p z₀ ll) (o : Placed p b ll) (h : b ≤ N) :
    ∃ t, Recover ll P u v i j (assembled ll P S u v i j) t ∧
      t ≤ recoveryRate k N * (1+jobSize (demands P ll)) := by
  obtain ⟨xs,t,f,x,w,m⟩ := gather_arms (P:=P) d o h (as₀:=demands P ll) (fun _ m => m)
  have y : (maskCost₀ xs u v i j).value = pivotMask S P (casesOf ll) id u v i j := by
    rw [mask_value,x,a.keys]
    rfl
  have l : mass ll ≤ N := (Nat.le_add_left ..).trans (o.count.trans h)
  rw [assembled,← y]
  exact ⟨_,.run (roster_value ..) f,recover_time l u v i j w m⟩

end
end FastLDMI.Blocking.Tree
