import FastLDMI.Blocking.Pipe.Tree.GatherSpec

/-! Output of arm recovery: the physical mask, idle stack and list of hit groups. -/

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

structure Extract (N : ℕ) (K : Type) where
  mask : Finset (Fin N)
  idle : List (Group N K)
  jobs : List (RequestArm N K)

def recoverCost (ll : List (Group N K)) (P : Finset (Fin N))
    (u v i j : Fin N) (xs : List (Fin N)) (t : ℕ) :=
  callWith 2+(divide P ll.reverse).cost+fields 2+callWith 1+t+
  callWith 5+(maskCost₀ xs u v i j).cost+produce 3

inductive Recover (ll : List (Group N K)) (P : Finset (Fin N))
    (u v i j : Fin N) : Extract N K → ℕ → Prop
  | run {w r xs t} : (divide P ll.reverse).value = (w.reverse,r) →
      GatherArms r xs t →
      Recover ll P u v i j ⟨(maskCost₀ xs u v i j).value,w,r⟩ (recoverCost ll P u v i j xs t)

theorem Recover.same {a b : Extract N K} (h : Recover ll P u v i j a t)
    (f : Recover ll P u v i j b n) : a = b ∧ t = n := by
  cases h with
  | run x y =>
    cases f with
    | run e w =>
      obtain ⟨r,rfl⟩ := Prod.mk.inj (x.symm.trans e)
      obtain rfl := List.reverse_inj.mp r
      obtain ⟨rfl,rfl⟩ := y.same w
      exact ⟨rfl,rfl⟩

def assembled (ll : List (Group N K)) (P S : Finset (Fin N)) (u v i j : Fin N) : Extract N K :=
  ⟨pivotMask S P (casesOf ll) id u v i j,idle P ll,demands P ll⟩

def jobSize (jobs : List (RequestArm N K)) := mass (jobs.map RequestArm.group)

def recoveryRate (k N : ℕ) := collectRate k N + 500*(N+1)

end
end FastLDMI.Blocking.Tree
