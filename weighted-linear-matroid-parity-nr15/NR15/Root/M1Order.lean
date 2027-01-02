import NR15.Root.M1Arrows

/-! Directed edges between the physical marks of reached components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew NR53.Skew.Hubs Finset Matrix NR15.Run
namespace M1
open NR15.Root.Flag.Topology NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}
  {a b : ℕ}

variable [DecidableEq H] {G : Finset H}

theorem choose_keys (A : List ℕ) (v : A.toFinset ⊆ G.image (key g)) :
    ∃ L : List H, L.toFinset ⊆ G ∧ L.map (key g) = A := by
  induction A with
  | nil => exact ⟨[],by simp⟩
  | cons j A ih =>
    rw [List.toFinset_cons,insert_subset_iff] at v
    obtain ⟨k,m,rfl⟩ := mem_image.mp v.1
    obtain ⟨L,b,rfl⟩ := ih v.2
    exact ⟨k::L,by rw [List.toFinset_cons]; exact insert_subset m b,rfl⟩

theorem recovered (d : Path.Heads E G) (v : Path.covers E G)
    (p : InputOK R x) (z : Shows (x,u) g)
    {L : List H} (b : L.toFinset = G)
    (q : L.Nodup) (y : L.Pairwise (Path.ahead E)) :
    ∃ J : List H, order (x,u) = Flow.Stack.repr 0 (J.map (key g)).reverse ∧
      J.Nodup ∧ J.toFinset = G ∧ J.Pairwise (Path.ahead E) := by
  obtain ⟨A,h,n,t,r⟩ := get_order d v p z b q y
  obtain ⟨J,c,rfl⟩ := choose_keys A t.subset
  have k : J.toFinset = G := by
    apply Subset.antisymm c
    intro i m
    have u : key g i ∈ (J.map (key g)).toFinset := t.symm ▸ mem_image_of_mem _ m
    obtain ⟨l,w,e⟩ := List.mem_map.mp (List.mem_toFinset.mp u)
    have j := List.mem_toFinset.mpr w
    exact keys_injective d (c j) m e ▸ j
  refine ⟨J,h,n.of_map _,k,?_⟩
  rw [List.pairwise_map] at r
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at n
  apply List.pairwise_iff_getElem.mpr
  intro i j m l t
  have br := d.bright _ (c (List.mem_toFinset.mpr (List.getElem_mem m)))
  exact order_keys p z br (List.pairwise_iff_getElem.mp n i j m l t)
    (List.pairwise_iff_getElem.mp r i j m l t)

theorem ordered [Fintype H] (p : InputOK R x) (z : Shows (x,u) g)
    (a : Path.NeutralFree D.B R.ofAxis R.hub) (w : R.NoInside D.B) :
    ∃ L : List H, order (x,u) = Flow.Stack.repr 0 (L.map (key g)).reverse ∧
      L.Nodup ∧ Path.Heads E L.toFinset ∧ Path.covers E L.toFinset ∧
      L.Pairwise (Path.ahead E) := by
  obtain ⟨G,d,v⟩ := Path.heads E
  obtain ⟨L,b,q,t⟩ := d.ordered a w
  have hL : L.toFinset = G := by
    ext k
    rw [List.mem_toFinset,← q,@List.mem_toFinset _ (fun a b => Classical.propDecidable (a=b))]
  obtain ⟨J,h,n,o,y⟩ := recovered d v p z hL b t
  exact ⟨J,h,n,o.symm ▸ d,o.symm ▸ v,y⟩


end M1
end NR15.Root.Flag
