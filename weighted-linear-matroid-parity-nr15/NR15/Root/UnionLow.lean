import NR15.Root.Spool

/-! Persistent disjoint sets rebuilt in reverse layer order. -/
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

def Flag (e : I → ℕ) (A : Finset I) (m : Mem Bool) := ∀ i, m (e i) = true ↔ i ∈ A
def Bound (E : I → Finset I) (A : Finset I) (e : I → ℕ) (z : Spool) :=
  Spool.ends z = Spool.edgeSet e E (rim E A)

theorem Bound.get (h : Bound E A e z) (g : n < z.1) :
    ∃ i ∈ rim E A, ∃ j ∈ E i, (e i,e j) = z.2 n := by
  rw [← Spool.mem_edgeSet,← h]
  exact mem_image_of_mem _ (mem_range.mpr g)

abbrev Indexing := Forest.Data × Mem ℕ
def glue (x : Indexing) (m : Mem Bool) (v : ℕ × ℕ) : Indexing :=
  if m v.2 then
    (Forest.merge x.1 (x.2 v.1) (x.2 v.2),Forest.after x.1 x.2 (x.2 v.1) (x.2 v.2))
  else x
def develop (x : Indexing) (m : Mem Bool) (z : Spool) :=
  scan x (fun i y => glue y m (z.2 i))

variable {x : Indexing}

theorem glued (a : i ∈ A) (b : j ∈ E i) (s : Symmetric E)
    (p : Clean E A e x.2) (g : Forest.Good (names e) x.1 x.2) (h : Flag e A m) :
    let y := glue x m (e i,e j)
    Clean E A e y.2 ∧ Forest.Good (names e) y.1 y.2 ∧
      (∀ k l, x.2 k = x.2 l → y.2 k = y.2 l) ∧ (j ∈ A → y.2 (e i) = y.2 (e j)) := by
  unfold glue
  dsimp only
  split
  next y =>
    have u := (h _).mp y
    refine ⟨?_,g.merge (g.root _ (named e i)) (g.root _ (named e j))
      (g.fixed _ (named e i)) (g.fixed _ (named e j)),
      fun _ _ q => (Forest.after_iff ..).mpr (.inl q),
      fun _ => (Forest.after_iff ..).mpr (.inr (.inl ⟨rfl,rfl⟩))⟩
    intro S c k m l z
    rcases (Forest.after_iff ..).mp z with q|⟨w,t⟩|⟨w,t⟩
    · exact p _ c _ m _ q
    · exact p _ c i (c _ u (p _ c _ m _ t.symm) (mem_inter.mpr ⟨s _ _ b,a⟩)) l w
    exact p _ c j (c _ a (p _ c _ m _ t.symm) (mem_inter.mpr ⟨b,u⟩)) l w
  next y => exact ⟨p,g,fun _ _ t => t,fun t => (y ((h _).mpr t)).elim⟩

theorem develop_ok (d : Bound E A e z) (s : Symmetric E) (h : Flag e A m)
    (p : Clean E A e x.2) (g : Forest.Good (names e) x.1 x.2) (v : n ≤ z.1) :
    let y := develop x m z n
    Clean E A e y.2 ∧ Forest.Good (names e) y.1 y.2 ∧
      (∀ k l, x.2 k = x.2 l → y.2 k = y.2 l) ∧
      ∀ i j, (e i,e j) ∈ (range n).image z.2 → j ∈ A → y.2 (e i) = y.2 (e j) := by
  induction n with
  | zero => exact ⟨p,g,fun _ _ t => t,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,c,q⟩ := ih (by omega)
    obtain ⟨i,u,j,t,y⟩ := d.get (by omega : n < z.1)
    obtain ⟨a₁,b₁,c₁,q₁⟩ := glued (x:=develop x m z n) (rim_sub _ _ u) t s a b h
    rw [show develop x m z (n+1) = glue (develop x m z n) m (e i,e j) by rw [y]; rfl]
    refine ⟨a₁,b₁,fun k l w => c₁ _ _ (c _ _ w),?_⟩
    intro i' j' w u'
    rw [range_add_one,image_insert,mem_insert,← y] at w
    rcases w with w|w
    · obtain ⟨f₁,f₂⟩ := Prod.mk.inj w
      have y : j ∈ A := (h j).mp (by rw [← f₂]; exact (h j').mpr u')
      rw [f₁,f₂]
      exact q₁ y
    exact c₁ _ _ (q _ _ w u')

theorem developed (d : Bound E A e z) (s : Symmetric E) (h : Flag e A m)
    (p : Clean E (core E A) e x.2) (g : Forest.Good (names e) x.1 x.2)
    (q : Joined E (core E A) e x.2) :
    let y := develop x m z z.1
    Clean E A e y.2 ∧ Forest.Good (names e) y.1 y.2 ∧ Joined E A e y.2 := by
  obtain ⟨c,b,u,t⟩ := develop_ok d s h (p.lift (core_sub ..)) g le_rfl (x:=x)
  have y (i) (w : i ∈ rim E A) (j) (v : j ∈ E i) (m : j ∈ A) :=
    t i j (by change (e i,e j) ∈ Spool.ends z; rw [d]; exact Spool.mem_edgeSet.mpr ⟨_,w,_,v,rfl⟩) m
  refine ⟨c,b,?_⟩
  intro i m₁ j m₂
  obtain ⟨v,w⟩ := mem_inter.mp m₂
  by_cases a : i ∈ rim E A
  · exact y _ a _ v w
  by_cases n : j ∈ rim E A
  · exact (y _ n _ (s _ _ v) m₁).symm
  exact u _ _ (q i (mem_sdiff.mpr ⟨m₁,a⟩) j (mem_inter.mpr ⟨v,mem_sdiff.mpr ⟨w,n⟩⟩))

end NR15.Root.DNS.Layers
