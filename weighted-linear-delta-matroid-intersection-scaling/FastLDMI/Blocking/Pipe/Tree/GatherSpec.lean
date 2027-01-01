import FastLDMI.Blocking.Pipe.Tree.RollCall

/-! Support and cost derive from the same deterministic sequence of arm lookups. -/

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

theorem gather_arms (d : Stock g A B k p z₀ ll) (q : Placed p b ll) (h : b ≤ N)
    (m : ∀ x ∈ as₀, x ∈ demands P ll) :
    ∃ xs t, GatherArms as₀ xs t ∧
      xs.toFinset = (as₀.map RequestArm.key).toFinset.biUnion (casesOf ll) ∧
      xs.length ≤ N*as₀.length ∧
      t ≤ collectRate k N * mass (as₀.map RequestArm.group) + 10 := by
  induction as₀ with
  | nil =>
    refine ⟨[],_,.nil,by simp,by simp,?_⟩
    simp only [List.map_nil,mass_nil]
    scalar_charges
  | cons r rs ih =>
    obtain ⟨y,_,w⟩ := demand_info (m r (.head _))
    have a := (q.limits _ y).2.trans h
    obtain ⟨xs,t,f,e,u,v⟩ := fetch_arm (d _ y).suits w a
    obtain ⟨ys,n,g,c,l,s⟩ := ih (fun _ z => m _ (.tail _ z))
    refine ⟨_,_,.cons f g,?_,?_,?_⟩
    · rw [concat_value,List.toFinset_append,e,c,List.map_cons,List.toFinset_cons,
        Finset.biUnion_insert,q.cases_eq h y (TF.Band.mem w)]
    · rw [concat_value,List.length_append,List.length_cons,Nat.mul_succ]
      omega
    rw [List.map_cons,mass_cons]
    exact bundle_time u v a s

def maskCost₀ (xs : List (Fin N)) (u v i j : Fin N) :=
  let a := writeSet (u::v::i::j::xs)
  Result.mk a.value (4*formNode 2+callWith 1+a.cost+produce 1)

theorem mask_value (xs : List (Fin N)) (u v i j : Fin N) :
    (maskCost₀ xs u v i j).value = ({i,j} ∪ (xs.toFinset ∪ {u,v})) := by
  ext;simp [maskCost₀,writeSet_value]

end
end FastLDMI.Blocking.Tree
