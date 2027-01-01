import FastLDMI.Window.Charge.Unique

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree.Match Arms.Dag MM Blocking.Emit Star Scan Polar Polar.Port Arbor
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {t : Finset V} {x y : Store V K} {D E : Data V K}
  {f : V → K} {z : Trace V} {w l : List V}

/-- Populate the permission list, charging each pointer lookup. -/
def permitList (m : V → V) (w : List V) : Result (List V) :=
  let p := Seq.maps (fun i => ⟨m i,steps [.read,.read,.read,.write]⟩) w
  let q := Seq.join w p.value
  ⟨q.value,p.cost+q.cost+steps [.read,.read,.read,.jump,.read,.read,.jump,.write]⟩

omit [Fintype V] in
theorem permitList_spec {m : V → V} (n : w.Nodup) (k : Distinct m w.toFinset) :
    (permitList m w).value.Nodup ∧ (permitList m w).value.toFinset = spread m w.toFinset ∧
      (permitList m w).value.length = 2*w.length ∧ (permitList m w).cost ≤ 14+21*w.length := by
  have t := Seq.maps_le (T:=4) (fun i => ⟨m i,4⟩) w m (fun _ => rfl) (fun _ => le_rfl)
  have b := distinct_iff.mp k
  have a : Set.InjOn m {x | x ∈ w} := by simpa only [List.coe_toFinset] using b.1
  have e : (w.map m ++ w).Nodup := by
    rw [List.nodup_append]
    refine ⟨n.map_on a,n,?_⟩
    intro i p j q h
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp p
    exact b.2 u (List.mem_toFinset.mpr v) (List.mem_toFinset.mpr (h.symm ▸ q))
  simp only [permitList,steps,List.length_cons,List.length_nil,Seq.join_eq]
  simp only [t.1,e,true_and,List.length_append,List.length_map,two_mul]
  constructor
  · ext i; simp [spread_mem]
  change (Seq.maps (fun i => ⟨m i,4⟩) w).cost + (3+8*w.length) + 8 ≤ _
  omega

end
end FastLDMI.Gliding
