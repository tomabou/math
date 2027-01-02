import NR15.Root.Collect

/-! A forward breadth-first scan, seeded by edges leaving the allowed set. -/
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

theorem SetBox.lists {f : Bool} {V : Finset ℕ}
    (h : support (SetBox.result m f z) = V) :
    Stack.Lists (SetBox.result m f z) V := by
  have p := (SetBox.precise m f z z.1).1
  refine ⟨h,?_⟩
  rw [← h,result,p.1,p.2]

theorem SetBox.start (p : z.ends = Spool.edgeSet e E A) (h : Flag e A m) :
    Stack.Lists (SetBox.result m true z) ((rim E A).image e) := by
  apply SetBox.lists
  ext k
  rw [SetBox.occurs,p]
  constructor
  · rintro ⟨v,u,y,rfl⟩
    obtain ⟨i,a,j,b,rfl⟩ := Spool.mem_edgeSet.mp u
    have w : j ∉ A := fun g => by simp [SetBox.test,(h _).mpr g] at y
    exact mem_image_of_mem e (mem_rim.mpr ⟨a,fun r => w (r b)⟩)
  intro u
  obtain ⟨i,w,rfl⟩ := mem_image.mp u
  obtain ⟨a,g⟩ := mem_rim.mp w
  obtain ⟨j,b,t⟩ := not_subset.mp g
  exact ⟨_,Spool.mem_edgeSet.mpr ⟨i,a,j,b,rfl⟩,
    by simp [test,show m (e j) ≠ true from mt (h _).mp t],rfl⟩

theorem SetBox.advance (p : Bound E A e z) (s : Symmetric E) (h : Flag e (core E A) m) :
    Stack.Lists (SetBox.result m false z) ((rim E (core E A)).image e) := by
  apply SetBox.lists
  ext k
  rw [SetBox.occurs,p,rim_core s]
  constructor
  · rintro ⟨v,u,y,rfl⟩
    obtain ⟨i,a,j,b,rfl⟩ := Spool.mem_edgeSet.mp u
    have w : j ∈ core E A := (h _).mp (by simpa [test] using y)
    exact mem_image_of_mem e (mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,a,b⟩,w⟩)
  intro u
  obtain ⟨j,w,rfl⟩ := mem_image.mp u
  obtain ⟨v,t⟩ := mem_inter.mp w
  obtain ⟨i,a,b⟩ := mem_biUnion.mp v
  exact ⟨_,Spool.mem_edgeSet.mpr ⟨_,a,_,b,rfl⟩,by simp [test,(h _).mpr t],rfl⟩

abbrev Wave := Mem Bool × ℕ × Stack
def seed (x : Stencil F) (u : Stack) (m : Mem Bool) : Wave :=
  (m,u.1,SetBox.result m true (Spool.form u (list x)))
def off (w : Wave) := Stack.spread w.2.2 w.1 (fun _ => false)
def save (x : Stencil F) (w : Wave) : Layer :=
  ((w.1,off w),w.2.2,Spool.form w.2.2 (list x))
def advance (x : Stencil F) (w : Wave) : Wave :=
  (off w,w.2.1-w.2.2.1,SetBox.result (off w) false (spool (save x w)))

structure Live (e : I → ℕ) (E : I → Finset I) (A : Finset I) (w : Wave) : Prop where
  active : Flag e A w.1
  total : w.2.1 = A.card
  front : Stack.Lists w.2.2 ((rim E A).image e)

variable {w : Wave}

theorem Live.off (p : Live e E A w) (h : Function.Injective e) :
    Flag e (core E A) (Layers.off w) := by
  intro i
  have d : e i ∈ support w.2.2 ↔ i ∈ rim E A := by simp [p.front.1,h.eq_iff]
  by_cases t : i ∈ rim E A
  · rw [Layers.off,Stack.spread_on (d.mpr t)]
    exact iff_of_false Bool.false_ne_true (fun x => (mem_sdiff.mp x).2 t)
  rw [Layers.off,Stack.spread_off (mt d.mp t),p.active]
  simp [core,t]

theorem Valid.seed (p : Valid K L δ e χ x μ A) (g : Stack.Lists u (A.image e))
    (h : Flag e A m) : Live e (edges K δ) A (seed x u m) :=
  ⟨h,g.2.trans (card_image_of_injective _ p.numbered),
    SetBox.start (Spool.form_correct (p:=list x) (E:=edges K δ) g p.numbered (fun _ h => p.names h)).2 h⟩

theorem Valid.save (p : Valid K L δ e χ x μ A) (h : Live e (edges K δ) A w) :
    At x e (edges K δ) A (save x w) := ⟨h.active,h.off p.numbered,h.front,rfl⟩

theorem Valid.advance (p : Valid K L δ e χ x μ A) (h : Live e (edges K δ) A w) :
    Live e (edges K δ) (core (edges K δ) A) (advance x w) := by
  refine ⟨h.off p.numbered,?_,SetBox.advance (p.tape (p.save h)).1 p.symmetry (h.off p.numbered)⟩
  change w.2.1-w.2.2.1 = _
  rw [h.total,h.front.2,card_image_of_injective _ p.numbered,core,card_sdiff_of_subset (rim_sub ..)]

end NR15.Root.DNS.Layers
