import NR15.DP.Relabel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}


variable {r s u : ℕ → ℕ} {B Y : Columns F} {χ ψ γ : ℕ → Bool}

def dark (V : Finset ℕ) (χ : ℕ → Bool) := V.filter (fun i => χ i)
def Colored (R : Finset ℕ) (γ : ℕ → Bool) (a : Col F) (k : Bool) :=
  ∀ i ∈ R, a i ≠ 0 → γ i ≠ k

def Bipartite (R V : Finset ℕ) (A : Columns F) (γ χ : ℕ → Bool) :=
  ∀ i ∈ V, Colored R γ (A i) (χ i)

theorem mem_dark : i ∈ dark V χ ↔ i ∈ V ∧ χ i = true := mem_filter

theorem Colored.disjoint {k m : Bool} (p : Colored R γ a k) (q : Colored R γ b m)
    (e : k ≠ m) (hi : i ∈ R) (v : a i ≠ 0) : b i = 0 := by
  by_contra w
  have r := p _ hi v
  have s := q _ hi w
  exact e (by cases h : γ i <;> cases k <;> cases m <;> simp_all)

theorem Classes.exterior_zero (p : Classes R V A r) (g : Open R V A)
    (e : Bipartite R V A γ χ) (hi : i ∈ V) (ne : χ (r i) ≠ χ i)
    (hj : j ∈ R) (hn : j ∉ cell V r i) : A i j = 0 := by
  obtain ⟨t,w⟩ := p.value i hi
  obtain ⟨k,hk,v⟩ := g.live _ (p.mem _ hi)
  have n : k ∉ cell V r i := fun h => v (g.dag _ (p.mem _ hi) _ hk (p.small h))
  have z := (e _ (p.mem _ hi)).disjoint (e _ hi) ne hk v
  rw [w _ hk n] at z
  rw [w _ hj hn,(mul_eq_zero.mp z).resolve_right v,zero_mul]

theorem Classes.no_light_exit (p : Classes R V A r) (g : Open R V A)
    (e : Bipartite R V A γ χ) (hi : i ∈ V)
    (m : r i = i) (dk : χ i = true) {C : Cut V R A}
    (u : C.part = cell V r i) (v : C.Tag a) (w : Colored R γ a false)
    (hj : j ∈ R) (l : j < i) : a j = 0 := by
  have nj : j ∉ C.part := fun h => l.not_ge (m ▸ p.small (u ▸ h))
  obtain ⟨k,hk,y⟩ := g.live i hi
  have nk : k ∉ C.part := fun h => y (g.dag i hi _ hk (m ▸ p.small (u ▸ h)))
  have z := (e _ hi).disjoint w (by simp [dk]) hk y
  have h : i ∈ C.part := by rw [u]; exact mem_cell.mpr ⟨hi,rfl⟩
  have t := (C.member h).determinant v hk nk hj nj
  rw [z,zero_mul] at t
  exact (mul_eq_zero.mp t).resolve_left y

/-- A class can become dark at its front only if a pivot or
an exchange of input axes occurred in this very class. -/
theorem Classes.survivor (p : Classes R V A r) (g : Open R V A)
    (e : Bipartite R V A γ χ) (pr : P ⊆ R) (sr : S ⊆ R)
    (q : Heads (V ∩ S) s) (m : Coarsens (V ∩ S) r s) (o : Open S (V ∩ S) B)
    (w : ∀ i ∈ V ∩ S, i ∉ E → ψ i = χ i ∧ ∀ j ∈ S, B i j = act P j (Y j) (A i))
    (hi : i ∈ dark (leaders (V ∩ S) s) ψ) :
    r i ∈ dark (leaders V r) χ ∪ (P ∩ V ∪ E).image r := by
  obtain ⟨v,x⟩ := mem_dark.mp hi
  obtain ⟨hv,z⟩ := q.leaders_iff.mp v
  have a := (mem_inter.mp hv).1
  by_cases h : r i ∈ (P ∩ V ∪ E).image r
  · exact mem_union_right _ h
  have ne : i ∉ E := fun a => h (mem_image_of_mem r (mem_union_right _ a))
  have u := w _ hv ne
  refine mem_union_left _ (mem_dark.mpr ⟨p.toHeads.self_mem a,?_⟩)
  by_contra d
  have c : χ (r i) ≠ χ i := by rwa [← u.1,x]
  obtain ⟨j,hj,y⟩ := o.live i hv
  have n : j ∉ cell V r i := by
    intro t
    have l := mem_cell.mp t
    have k : j ∈ V ∩ S := mem_inter.mpr ⟨l.1,hj⟩
    apply y
    exact o.dag i hv j hj ((m _ k _ hv l.2).trans z ▸ q.low _ k)
  have b : Vanish P (A i) := by
    intro k hk
    refine p.exterior_zero g e a c (pr hk) ?_
    intro l
    obtain ⟨z,f⟩ := mem_cell.mp l
    exact h (mem_image.mpr ⟨k,mem_union_left _ (mem_inter.mpr ⟨hk,z⟩),f⟩)
  exact y (by rw [u.2 _ hj,act,b.right,p.exterior_zero g e a c (sr hj) n,sub_self])


end NR15.DP
