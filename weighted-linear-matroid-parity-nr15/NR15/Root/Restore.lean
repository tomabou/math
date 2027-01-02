import NR15.Root.Markers

/-! Restoring the active desk from persistent layer snapshots. -/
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

abbrev Layer := (Mem Bool × Mem Bool) × Stack × Spool
def before (l : Layer) := l.1.1
def next (l : Layer) := l.1.2
def front (l : Layer) := l.2.1
def spool (l : Layer) := l.2.2

structure At (x : Stencil F) (e : I → ℕ) (E : I → Finset I) (A : Finset I) (l : Layer) : Prop where
  active : Flag e A (before l)
  inside : Flag e (core E A) (next l)
  scan : Stack.Lists (front l) ((rim E A).image e)
  form : spool l = Spool.form (front l) (list x)

structure Base (e : I → ℕ) (E : I → Finset I) (T : Finset I) (y : Desk) (r : Mem ℕ) : Prop where
  good : Forest.Good (names e) y.1 r
  rest : Rest e T y.2
  clean : Clean E T e r
  join : Joined E T e r

variable {l : Layer} {y : Desk}

theorem Valid.tape (p : Valid K L δ e χ x μ A) (h : At x e (edges K δ) A l) :
    Bound (edges K δ) A e (spool l) ∧
      (front l).1 + (spool l).1 ≤ units x μ e (rim (edges K δ) A) := by
  rw [h.form]
  obtain ⟨b,s⟩ := Spool.form_correct (p:=list x) (E:=Layers.edges K δ) h.scan p.numbered
    (fun _ m => p.names (rim_sub _ _ m))
  refine ⟨s,?_⟩
  rw [b,h.scan.2,card_image_of_injective _ p.numbered]
  have u := sum_le_sum (s:=rim (Layers.edges K δ) A) (fun i g => p.length (rim_sub _ _ g))
  simpa [sum_add_distrib,units] using u

def overlay (x : Stencil F) (l : Layer) (y : Desk) (v : Mem ℕ) (p : Mem Cell) : Desk :=
  (y.1,Stack.spread (front l) p (fresh x v))
def graft (x : Stencil F) (l : Layer) (y : Desk) (r : Mem ℕ) :=
  overlay x l y (choices x (before l) (front l)) (queued (next l) r (spool l) y.2)

theorem Valid.restore (p : Valid K L δ e χ x μ A) (h : At x e (Layers.edges K δ) A l)
    (b : Base e (Layers.edges K δ) (core (Layers.edges K δ) A) y r) :
    Desk.Valid (sparseTrial K L A) δ e (graft x l y r) r := by
  refine ⟨p.numbered,b.good,?_⟩
  rintro _ ⟨m,u⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have d : e i ∈ support (front l) ↔ i ∈ rim (Layers.edges K δ) A := by
    simp [h.scan.1,p.numbered.eq_iff]
  unfold graft overlay
  dsimp only
  by_cases g : i ∈ rim (Layers.edges K δ) A
  · have v : i ∉ core (Layers.edges K δ) A := fun a => (mem_sdiff.mp a).2 g
    have c := b.clean.singleton v
    rw [u] at c
    rw [c,Stack.spread_on (d.mpr g)]
    exact p.cell h.active h.scan g
  rw [Stack.spread_off (mt d.mp g)]
  exact quiet b.clean p.links p.symmetry b.join p.numbered b.rest (p.tape h).1 h.inside u g

def settle (y : Desk) (l : Layer) (f : Forest.Data) : Desk :=
  (f,Stack.spread (front l) y.2 (fun _ => (true,0,Stack.zero)))
def rise (y : Desk) (l : Layer) (r : Mem ℕ) :=
  let t := develop (y.1,r) (before l) (spool l) (spool l).1
  (settle y l t.1,t.2)

theorem Valid.extend (p : Valid K L δ e χ x μ A) (h : At x e (Layers.edges K δ) A l)
    (b : Base e (Layers.edges K δ) (core (Layers.edges K δ) A) y r) :
    Base e (Layers.edges K δ) A (rise y l r).1 (rise y l r).2 := by
  obtain ⟨c,g,u⟩ := developed (x:=(y.1,r)) (p.tape h).1 p.symmetry h.active b.clean b.good b.join
  refine ⟨g,?_,c,u⟩
  intro i
  have d : e i ∈ support (front l) ↔ i ∈ rim (Layers.edges K δ) A := by
    simp [h.scan.1,p.numbered.eq_iff]
  change Stack.spread (front l) y.2 (fun _ => (true,0,Stack.zero)) (e i) = _
  by_cases v : i ∈ rim (Layers.edges K δ) A
  · rw [Stack.spread_on (d.mpr v),decide_eq_true (rim_sub _ _ v)]
  have a : i ∈ core (Layers.edges K δ) A ↔ i ∈ A := by simp [core,v]
  rw [Stack.spread_off (mt d.mp v),b.rest,decide_eq_decide.mpr a]

end NR15.Root.DNS.Layers
