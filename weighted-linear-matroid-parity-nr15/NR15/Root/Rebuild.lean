import NR15.Root.Paths

/-! The dynamic norm table is certified by local equations. After
editing one leaf, exactly one node at a time can be incorrect. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A z : Grid F} {s : Shape} {l : Stack} {v t j : ℕ}

def entry (s : Shape) (A z : Grid F) (v i : ℕ) :=
  if v < s.1 then first (z (2*v) i) (z (2*v+1) i)
  else if s.2 v = 0 then 0 else A i (s.2 v-1)

def row (s : Shape) (A z : Grid F) (v : ℕ) (l : Stack) :=
  Stack.spread l (fun _ => 0) (entry s A z v)
def rewrite (s : Shape) (A z : Grid F) (v : ℕ) (l : Stack) :=
  store z v (row s A z v l)
def edit (s : Shape) (v j : ℕ) : Shape := (s.1,store s.2 v j)

def Consistent (s : Shape) (A z : Grid F) (v : ℕ) (l : Stack) :=
  ∀ w ∈ nodes s.1, w ≠ v → ∀ i ∈ support l, z w i = entry s A z w i

theorem Consistent.edit (p : Consistent s A z 0 l) (v j : ℕ) :
    Consistent (edit s v j) A z v l := by
  intro w m h i t
  rw [p _ m (Nat.ne_of_gt (mem_Ico.mp m).1) _ t]
  simp [RangeCheck.edit,entry,store_other _ _ h]

theorem Consistent.advance (p : Consistent s A z v l) :
    Consistent s A (rewrite s A z v l) (v/2) l := by
  intro w m h i t
  have h₁ : 2*w ≠ v := by omega
  have h₂ : 2*w+1 ≠ v := by omega
  have r : entry s A (rewrite s A z v l) w i = entry s A z w i := by
    simp only [entry,rewrite,store_other _ _ h₁,store_other _ _ h₂]
  rw [r]
  by_cases k : w = v
  · subst w
    rw [rewrite,store_same,row,Stack.spread_on t]
  rw [rewrite,store_other _ _ k,p _ m k _ t]

theorem Consistent.empty (h : ∀ j, s.2 j = 0) :
    Consistent s A (fun _ _ => 0) 0 l := by
  intro w m _ i t
  simp [entry,h,first]

theorem Consistent.norm (p : Consistent s A z 0 l) (d : ProperShape s) {v : ℕ}
    (m : v ∈ nodes s.1) : Norm A (support l) (part s v) (z v) := by
  have g := d.valid
  have q := p _ m (ne_of_gt (mem_Ico.mp m).1)
  have a (f : Mem F) (e : ∀ i ∈ support l, z v i = f i)
      (t : Norm A (support l) (part s v) f) : Norm A (support l) (part s v) (z v) :=
    ⟨fun i h => by rw [e _ h]; exact t.1 _ h,
     fun i h j r x b y => by rw [e _ h,e _ r]; exact t.2 _ h _ r _ b y⟩
  refine a (fun i => entry s A z v i) q ?_
  by_cases h : v < s.1
  · obtain ⟨b,c⟩ := children m h
    have t := (p.norm d b).join (p.norm d c)
    rw [g.split _ m h]
    simpa only [entry,h,ite_true] using t
  rw [g.last _ m (le_of_not_gt h)]
  by_cases y : s.2 v = 0
  · simpa [leaf,entry,h,y] using norm_empty A (support l)
  simpa [leaf,entry,h,y] using norm_one A (support l) (s.2 v-1)
termination_by 2*s.1-v
decreasing_by all_goals simp only [nodes,mem_Ico] at *; omega

end NR15.Root.DNS.RangeCheck
