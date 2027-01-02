import NR15.DP.Force

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


variable {C : Cut V R A}

theorem Cut.Tag.erase (u : C.Tag a) (h : Pair V A a b P) (sub : P ⊆ R)
    (e : ∀ i ∈ R, i ∉ C.part → c i = b i) : Pair V A a c P := by
  obtain ⟨t,w⟩ := u
  rw [pair_split sub C.sub C.rank w] at h ⊢
  refine ⟨?_,h.2⟩
  exact ⟨h.1.two,fun x j g k => h.1.inject x j g ((read_congr (P:=P \ C.part)
    (fun _ _ => rfl) (fun i hi => (e i (sub (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2).symm)).trans k)⟩

theorem SameOutside.best (h : SameOutside R V A a b c) (g : Open R V A)
    (v : Present R a) (m : Best R (Pair V A a b) P) :
    Best R (Pair V A a c) P := by
  have e : ∀ i ∈ R, i ∉ (g.fullCut v).part → b i = c i :=
    fun _ hi ni => h _ hi (by rwa [← g.part v])
  exact m.transfer fun _ sub =>
    ⟨fun k => (g.tag v).erase k sub fun _ hi ni => (e _ hi ni).symm,
      fun k => (g.tag v).erase k sub e⟩

/-- A rank-one cut used by a successful probe can have no surviving
reachable position, including rows absent from the success support. -/
theorem Cut.Tag.dies (u : C.Tag a) (h : Pair V A a b P) (sub : P ⊆ R)
    (r : Reach R V A a b P i) : i ∉ C.part := r.outside h sub u

theorem Miss.dies (k : Miss R V A a (A i)) (hv : i ∈ V)
    (h : Pair V A a b P) (sub : P ⊆ R) (r : Reach R V A a b P i) : False := by
  obtain ⟨D,u,v⟩ := k
  obtain ⟨B,m,e⟩ := D.add hv r.row.1 v
  exact (u.up m).dies h sub r (by rw [e]; exact mem_insert_self ..)

theorem Best.fiber_dead (h : Best R (Pair V A a b) P) :
    Disjoint (fiber R V A a ∪ fiber R V A b) (living R V A a b P) := by
  refine disjoint_left.mpr ?_
  intro k hk hq
  have r := mem_living.mp hq
  rcases mem_union.mp hk with t|t
  · obtain ⟨v,m⟩ := mem_fiber.mp t
    exact m.dies v h.ok h.sub r
  obtain ⟨v,m⟩ := mem_fiber.mp t
  exact m.dies v h.swap.ok h.sub (r.map fun _ _ _ p => p.swap)

theorem Open.preserve (_g : Open R V A) (k : Miss R V A c d)
    (h : Best R (Pair V A a b) P) {Y : Columns F}
    (u : ∀ i ∈ living R V A a b P, Project V A a b P i (Y i)) :
    let S := living R V A a b P
    let T := rotate P Y
    Miss S (V ∩ S) (T ∘ A) (T c) (T d) := by
  obtain ⟨D,x,y⟩ := k
  obtain ⟨U,_,z⟩ := Cut.after h.ok h.sub D
    (fun _ r => (mem_living.mp r).row.1) Y u
  exact ⟨U,z _ x,z _ y⟩


end NR15.DP
