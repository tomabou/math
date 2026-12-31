import NR53.SwingDates

/-! The same starter and the same step program work at every size. The time on the left is the sum of their actual evaluations; construction of the matrix and clock inputs to these calls is separate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look

/-! A static test on the old forest. Only levels reachable within the remaining number of strictly positive steps matter. The two tests separate construction of the order from selection of the pivot. -/
section
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}

def rewind (p : Fin n → ℤ) (h : Fin n → Pile F) (j : Fin n) :=
  stretch p j (-((h j).1:ℤ))

def LocalMark (base : Mem ℕ) (pivot : Bool) (s : Fin n → ℤ) (h : Fin n → Pile F)
    (L : Set (Fin n)) (j : Fin n) :=
  ∀ k, k ∈ childAt h L k → L.ncard < 2*(childAt h L k).ncard →
    ∀ i ∈ childAt h L k,
    (pivot = false → ∀ a ∈ L, base i.val ≤ base a.val → a ∈ childAt h L k) ∧
    (pivot = true → j ≠ i → s j = s i → (Pile.top (h i)).2.2.1 ≠ 0 →
      j ∈ childAt h L k ∧ (k = j ∨ base i.val < base j.val))

def Marked (base : Mem ℕ) (pivot : Bool) :
    ℕ → (Fin n → ℤ) → (Fin n → Pile F) → Set (Fin n) → Fin n → Prop
  | 0,_,_,_,_ => True
  | t+1,p,h,L,j => 0 < (h j).1 →
      LocalMark base pivot (rewind p h j) h L j ∧
      ∀ k, k ∈ childAt h L k → Marked base pivot t (rewind p h j) (lower h) (childAt h L k) k

theorem Marked.empty (e : (h j).1 = 0) : Marked base pivot t p h L j := by
  cases t <;> simp [Marked,e]

theorem Marked.reduce (a : Marked base pivot (t+1) p h L j) :
    Marked base pivot t p h L j := by
  induction t generalizing p h L j with
  | zero => trivial
  | succ t ih =>
    intro l
    exact ⟨(a l).1,fun k v => ih ((a l).2 k v)⟩

theorem moved_child (d : ∀ i ∈ L, (h i).2 = (f i).2) (k : Fin n) :
    childAt h L k = childAt f L k := by
  ext i
  exact and_congr_right fun a => by simp only [Pile.top,d i a]

theorem LocalMark.move (a : LocalMark base pivot p h L j) (u : j ∈ L)
    (d : ∀ i ∈ L, (h i).2 = (f i).2) (s : ∀ i ∈ L, p i = q i) :
    LocalMark base pivot q f L j := by
  intro k b l i g
  rw [← moved_child d] at b l g ⊢
  have z := a k b l i g
  rw [s _ u,s _ g.1,show Pile.top (h i) = Pile.top (f i) by simp only [Pile.top,d _ g.1]] at z
  exact z

/-! The order tests use the original prices, so shortening a live branch does not change the tests at that branch or below it. -/
theorem Marked.move (a : Marked base pivot t p h L j) (u : j ∈ L)
    (d : ∀ i ∈ L, h i = f i) (s : ∀ i ∈ L, p i = q i) :
    Marked base pivot t q f L j := by
  induction t generalizing p h q f L j with
  | zero => trivial
  | succ t ih =>
    have e (i) (l : i ∈ L) : (h i).2 = (f i).2 := congrArg Prod.snd (d i l)
    have g (i) (l : i ∈ L) : rewind p h j i = rewind q f j i := by
      simp only [rewind,stretch,s i l,d j u]
    intro l
    rw [← d j u] at l
    refine ⟨(a l).1.move u e g,?_⟩
    intro k c
    rw [← moved_child e] at c ⊢
    exact ih ((a l).2 k c) c (fun i r => by simp only [lower,d i r.1]) (fun i r => g i r.1)

theorem Marked.slide (a : Marked base pivot t p h L j) (u : j ∈ L)
    (d : ∀ i ∈ L, (h i).2 = (f i).2) (l : 0 < (f j).1 → 0 < (h j).1)
    (s : 0 < (f j).1 → ∀ i ∈ L, rewind p h j i = rewind q f j i) :
    Marked base pivot t q f L j := by
  cases t with
  | zero => trivial
  | succ t =>
    intro y
    refine ⟨(a (l y)).1.move u d (s y),?_⟩
    intro k c
    rw [← moved_child d] at c ⊢
    exact ((a (l y)).2 k c).move c
      (fun i r => by simp only [lower,Pile.pop,Pile.top,d i r.1]) (fun i r => s y i r.1)

def Begin (n : ℕ) (x : Cabinet F) (base : Mem ℕ) (pivot : Bool) (t : ℕ) :=
  ∀ i : Fin n, Marked base pivot t (evalAt n x.1.1.1.2) (piles n x)
    {l | currentPin n x l = currentPin n x i} (currentPin n x i)

theorem Begin.flat {x : Cabinet F} (e : ∀ i : Fin n, (piles n x i).1 = 0) :
    Begin n x base pivot t := fun _ => Marked.empty (e _)

/-! Before and after opening, a nongrowing group is exactly one of the physical groups. Centers and whole sets agree. -/
section
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)

section

include w

def groupOf (i : Fin n) := {l | w.parts.ofAxis l = w.parts.ofAxis i}
def splitOf (i : Fin n) := {l | w.peel.pin l = w.peel.pin i}

def Primed (base : Mem ℕ) (pivot : Bool) (t : ℕ) :=
  ∀ i : Fin n, w.guide.stage.level i ≠ 2 →
    Marked base pivot t (evalAt n x.1.1.1.2) (piles n x) (w.groupOf i) (w.guide.stage.pin i)

theorem group_pin (i : Fin n) : w.guide.stage.pin i ∈ w.groupOf i :=
  Subtype.ext (w.guide.stage.fixed i)

theorem group_old (l : w.guide.stage.level i ≠ 2) :
    w.groupOf i = {j | R.ofAxis j = R.ofAxis i} ∧ w.guide.stage.pin i = R.hub (R.ofAxis i) := by
  have m := mt (w.guide.hot i).mpr l
  have a : w.guide.stage.pin i = R.hub (R.ofAxis i) := ite_eq_right m
  have b : R.ofAxis (w.parts.ofAxis i).val = R.ofAxis i := by
    change R.ofAxis (w.guide.stage.pin i) = _
    rw [a,R.own]
  refine ⟨Set.ext fun j => ?_,a⟩
  have u : ¬ w.res.full ((startHubs R x.1.1).ofAxis (w.parts.ofAxis i).val) := by
    change ¬ w.res.full (R.ofAxis _)
    rw [b]; exact m
  rw [← b]
  exact w.guide.single (w.parts.ofAxis i) u j

theorem begin_primed (a : Begin n x base pivot t) : w.Primed base pivot t := by
  intro i l
  obtain ⟨f,r⟩ := w.group_old l
  have y := a i
  simp only [(printed w.state.root.data).1,home_iff] at y
  rw [f,r]; exact y

theorem within_group : w.splitOf i ⊆ w.groupOf i := by
  intro j e
  exact (w.peel.parent j).symm.trans ((congrArg w.parts.ofAxis e).trans (w.peel.parent i))

include v in
theorem next_group (l : v.guide.stage.level i ≠ 2) :
    v.groupOf i = w.splitOf i ∧ v.guide.stage.pin i = w.peel.pin i := by
  obtain ⟨a,b⟩ := v.group_old l
  refine ⟨a.trans (Set.ext fun _ => Subtype.ext_iff),b⟩

end

/-! A branch outside the growing regions keeps the same stack apart from its top length, until the time it opens. -/
section

include w

theorem group_level (e : j ∈ w.groupOf i) : w.guide.stage.level j = w.guide.stage.level i :=
  (Save.stage_at w.guide _ j e).trans (w.guide.stage.common i)

theorem cold_store (e : w.guide.stage.level i ≠ 2) :
    w.stored i = if w.guide.stage.level i = 1 then
      Pile.resize (piles n x i) ((piles n x i).1 - elapsed x) else piles n x i := by
  have b : ¬Save.Fused w.guide (w.guide.toHead i) :=
    fun r => e ((w.guide.stage.common i).symm.trans r.1)
  rw [stored,Save.record,ite_eq_right b,Save.update,ite_eq_right e]

theorem cold_tail (e : w.guide.stage.level i ≠ 2) :
    (w.stored i).2 = (piles n x i).2 := by
  rw [w.cold_store e]
  split <;> rfl

theorem cold_charge (l : w.guide.stage.level i = 1) (e : j ∈ w.groupOf i) :
    w.price j = stretch (evalAt n x.1.1.1.2) (w.guide.stage.pin i) (-(elapsed x:ℤ)) j := by
  have b : w.guide.stage.pin j = w.guide.stage.pin i := congrArg Subtype.val e
  rw [price,Guide.advance,w.guide.speed,w.group_level e,l,b,stretch]
  by_cases f : w.guide.stage.pin i = j <;> simp [f]

theorem hold_part (m : ¬ w.opening (w.parts.ofAxis i)) :
    w.splitOf i = w.groupOf i ∧ w.peel.pin i = w.guide.stage.pin i := by
  refine ⟨Set.Subset.antisymm w.within_group ?_,(Released.kept w.peel m).1⟩
  intro j e
  exact congrArg Subtype.val (w.same_child m e)

theorem hold_stack (m : ¬ w.opening (w.parts.ofAxis i)) (e : j ∈ w.groupOf i) :
    piles n (hopBack x) j = w.stored j := by
  have g : piles n (hopBack x) j = w.peel.pile j := w.registered.pop j
  rw [g,Peel.pile,show w.parts.ofAxis j = w.parts.ofAxis i from e,ite_eq_right m]

end

end

end

end NR53.Front.Look
