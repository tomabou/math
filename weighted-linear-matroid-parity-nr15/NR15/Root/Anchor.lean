import NR15.Root.Stencil

/-! One specific external nonzero entry per marked frontier name. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}

def outer (m : Mem Bool) (l : Stack) :=
  Stack.takeIf (fun k => !m k) l l.1
def pick (m : Mem Bool) (l : Stack) (i : ℕ) :=
  let z := outer m l
  if z.1 = 0 then i else z.top
def choices (x : Stencil F) (m : Mem Bool) (u : Stack) :=
  Stack.spread u (fun _ => 0) (fun i => pick m (contact x i) i)

theorem outer_names (p : Stack.Names e u S) (h : Flag e A m) :
    Stack.Names e (outer m u) (S \ A) := by
  have y := p.take (fun i => !m i)
  have q : S.filter (fun i => (!m (e i)) = true) = S \ A := by
    ext i; simp [← h i]
  rwa [q] at y

theorem Valid.choose (p : Valid K L δ e χ x μ A) (h : Flag e A m) (b : i ∈ A) :
    let t := pick m (contact x (e i)) (e i)
    (t = e i ∧ ¬Exposed K A i) ∨
    (t ≠ e i ∧ ∃ j ∉ A, K j i ≠ 0 ∧ t = e j) := by
  have y := outer_names (p.matrix.2 i b) h
  unfold pick
  dsimp only
  split
  next a =>
    left
    refine ⟨rfl,?_⟩
    rintro ⟨j,u,w⟩
    have z : j ∈ hits K i \ A := mem_sdiff.mpr ⟨mem_hits.mpr w,u⟩
    rw [y.zero a] at z
    exact (notMem_empty _) z
  next a =>
    obtain ⟨j,v,w⟩ := y.head (Nat.pos_of_ne_zero a)
    obtain ⟨c,t⟩ := mem_sdiff.mp v
    exact Or.inr ⟨fun f => t ((p.numbered (w.trans f)).symm ▸ b),j,t,mem_hits.mp c,w.symm⟩

def data (x : Stencil F) (m : Mem Bool) (u : Stack) : Sparse.Data F :=
  ((x.1.1,choices x m u),m,color x)

theorem Valid.setup (p : Valid K L δ e χ x μ A) (h : Flag e A m)
    (g : Stack.Lists u ((rim (edges K δ) A).image e)) :
    Sparse.Setup K e χ A (data x m u) μ := by
  refine ⟨p.white,p.matrix,?_,h,p.palette,p.width⟩
  intro i t y
  obtain ⟨j,b,w⟩ := y
  have n : i ∈ rim (edges K δ) A :=
    mem_rim.mpr ⟨t,fun z => b (z (mem_union_left _ (mem_hits.mpr w)))⟩
  have v : e i ∈ support u := g.1.symm ▸ mem_image_of_mem _ n
  change ∃ j ∉ A, _ ∧ choices x m u (e i) = _
  rw [choices,Stack.spread_on v]
  exact ((p.choose h t).resolve_left (fun f => f.2 ⟨_,b,w⟩)).2

def fresh (x : Stencil F) (w : Mem ℕ) (i : ℕ) : Cell :=
  if w i = i then (true,0,list x i) else (true,i+1,link x i)

theorem Valid.cell (p : Valid K L δ e χ x μ A) (h : Flag e A m)
    (g : Stack.Lists u ((rim (edges K δ) A).image e)) (s : i ∈ rim (edges K δ) A) :
    Cell.Good (sparseTrial K L A) δ e {i} (fresh x (choices x m u) (e i)) := by
  have v : e i ∈ support u := g.1.symm ▸ mem_image_of_mem _ s
  have t := (mem_rim.mp s).1
  rw [fresh,choices,Stack.spread_on v]
  rcases p.choose h t with ⟨b,j⟩ | ⟨b,j,e,y,_⟩
  · rw [ite_eq_left b,p.adjacency _ t]
    exact Cell.dark p.links (p.graph _ t) j (p.matrix.2 i t)
  rw [ite_eq_right b]
  exact Cell.start p.links (p.graph _ t) (show Exposed K A i from ⟨_,e,y⟩)

end NR15.Root.DNS.Layers
