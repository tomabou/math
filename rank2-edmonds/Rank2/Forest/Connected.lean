import Rank2.Forest.Screen

/-!
# Spanning forest of a finite static relation

Only combinatorial data occur in this construction. The edge relation
is filled by Boolean tests. It carries no scalar values. Any shortest
path tree in a connected component can be used for the new ratios.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Graph
open Internal
open scoped Classical

variable {m : ℕ} {D : Support m} {E : Fin m → Fin m → Prop}
    {r u v w : Fin m} {d e : ℕ}

inductive Walk (E : Fin m → Fin m → Prop) (r : Fin m) : Fin m → ℕ → Prop where
  | origin : Walk E r r 0
  | step {u v : Fin m} {d : ℕ} : Walk E r u d → E u v → Walk E r v (d+1)

theorem Walk.append (h : Walk E r u d) (h' : Walk E u v e) : Walk E r v (d+e) := by
  induction h' with
  | origin => exact h
  | step _ he ih => exact ih.step he

theorem Walk.single (h : E u v) : Walk E u v 1 := .step .origin h

theorem Walk.reverse (h : Walk E r u d) (hs : ∀ i j, E i j → E j i) :
    Walk E u r d := by
  induction h with
  | origin => exact .origin
  | step _ he ih =>
    rw [Nat.add_comm]
    exact (single (hs _ _ he)).append ih

def Reach (E : Fin m → Fin m → Prop) (u v : Fin m) := ∃ d, Walk E u v d

theorem Reach.refl (E : Fin m → Fin m → Prop) (v : Fin m) : Reach E v v := ⟨0,.origin⟩

theorem Reach.trans (h : Reach E r u) (h' : Reach E u v) : Reach E r v := by
  obtain ⟨_,hw⟩ := h
  obtain ⟨_,hw'⟩ := h'
  exact ⟨_,hw.append hw'⟩

theorem Reach.symm (h : Reach E r u) (hs : ∀ i j, E i j → E j i) : Reach E u r := by
  obtain ⟨_,hw⟩ := h
  exact ⟨_,hw.reverse hs⟩

def dist (E : Fin m → Fin m → Prop) (u v : Fin m) :=
  if h : Reach E u v then Nat.find h else 0

theorem Reach.shortest (h : Reach E r u) : Walk E r u (dist E r u) := by
  rw [dist,dite_eq_left h]
  exact Nat.find_spec h

theorem Walk.lower (h : Walk E r u d) : dist E r u ≤ d := by
  have he : Reach E r u := ⟨_,h⟩
  rw [dist,dite_eq_left he]
  exact Nat.find_min' he h

theorem zero (E : Fin m → Fin m → Prop) (r : Fin m) : dist E r r = 0 :=
  Nat.eq_zero_of_le_zero (Walk.lower .origin)

theorem Walk.predecessor (h : Walk E r u d) (hne : u ≠ r) :
    ∃ i, Reach E r i ∧ E i u ∧ dist E r i + 1 ≤ d := by
  cases h with
  | origin => exact (hne rfl).elim
  | step h he => exact ⟨_,⟨_,h⟩,he,Nat.succ_le_succ h.lower⟩

def least {P : Fin m → Prop} (h : ∃ i, P i) : Fin m :=
  (Finset.univ.filter P).min' (by simpa [Finset.Nonempty] using h)

theorem least_spec {P : Fin m → Prop} (h : ∃ i, P i) : P (least h) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem least_le {P : Fin m → Prop} (h : ∃ i, P i) {i : Fin m} (hi : P i) :
    least h ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

/-- Ties are broken by vertex number, as in the sparse queue program. -/
def prev (E : Fin m → Fin m → Prop) (r u : Fin m) :=
  if h : Reach E r u ∧ u ≠ r then least (h.1.shortest.predecessor h.2) else r

theorem prev_eq (E : Fin m → Fin m → Prop) (r : Fin m) : prev E r r = r :=
  dite_eq_right (by simp)

theorem prev_spec (h : Reach E r u) (hne : u ≠ r) :
    Reach E r (prev E r u) ∧ E (prev E r u) u ∧
     dist E r u = dist E r (prev E r u) + 1 := by
  rw [prev,dite_eq_left (And.intro h hne)]
  obtain ⟨hi,he,hd⟩ := least_spec (h.shortest.predecessor hne)
  exact ⟨hi,he,le_antisymm (hi.shortest.step he).lower hd⟩

theorem prev_le (h : Reach E r u) (hne : u ≠ r) (hv : Reach E r v)
    (he : E v u) (hd : dist E r v + 1 ≤ dist E r u) : prev E r u ≤ v := by
  rw [prev,dite_eq_left (And.intro h hne)]
  exact least_le _ ⟨hv,he,hd⟩

def component (E : Fin m → Fin m → Prop) (r : Fin m) : Support m :=
  fun v => decide (Reach E r v)

@[simp] theorem mem (E : Fin m → Fin m → Prop) (r u : Fin m) :
    component E r u = true ↔ Reach E r u := decide_eq_true_iff

def tree (E : Fin m → Fin m → Prop) (r : Fin m) : Tree (component E r) where
  root := r
  parent := prev E r
  depth := dist E r
  mem := (mem ..).mpr (.refl ..)
  rooted := prev_eq E r
  base := zero E r
  stays := by
    intro i hi
    by_cases h : i = r
    · rw [h,prev_eq]
      exact (mem ..).mpr (.refl ..)
    · exact (mem ..).mpr (prev_spec ((mem ..).mp hi) h).1
  up := fun _ hi hn => (prev_spec ((mem ..).mp hi) hn).2.2

theorem tree_oriented {K : Type} [Field K] {C : Mid m K} {b : Right m K}
    (ho : ∀ i j, E i j → orient C b i j ≠ 0 ∧ orient C b j i ≠ 0)
    (r : Fin m) : (tree E r).Oriented C b := by
  intro i hi hn
  exact ho _ _ (prev_spec ((mem ..).mp hi) hn).2.1

def first (E : Fin m → Fin m → Prop) (r : Fin m) :=
  ∀ u, Reach E r u → r ≤ u

abbrev Roots (E : Fin m → Fin m → Prop) (D : Support m) :=
  {r // D r = true ∧ first E r}

structure Valid (D : Support m) (E : Fin m → Fin m → Prop) : Prop where
  symm : ∀ i j, E i j → E j i
  target : ∀ i j, E i j → D j = true

theorem Valid.inside (h : Valid D E) (hr : D r = true) :
    Inside (component E r) D := by
  intro v hv
  obtain ⟨_,hw⟩ := (mem ..).mp hv
  cases hw with
  | origin => exact hr
  | step _ he => exact h.target _ _ he

theorem Valid.root (h : Valid D E) (hr : D r = true) :
    ∃ i : Roots E D, component E i.val r = true := by
  let s := Finset.univ.filter fun u => Reach E r u
  have hs : s.Nonempty := ⟨r,by simp [s,Reach.refl]⟩
  let a := s.min' hs
  have hm : Reach E r a := (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
  have ha : D a = true := h.inside hr _ ((mem ..).mpr hm)
  have hf : first E a := fun u hu =>
    Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm.trans hu⟩)
  exact ⟨⟨a,ha,hf⟩,(mem ..).mpr (hm.symm h.symm)⟩

theorem Valid.partition (h : Valid D E) :
    Partition D (fun i : Roots E D => component E i.val) := by
  refine ⟨fun _ hr => h.root hr,fun i => h.inside i.property.1,?_⟩
  intro i j hne v hv
  have hi := (mem E i.val v).mp hv
  cases he : component E j.val v
  · rfl
  · have hj := (mem ..).mp he
    exact (hne (Subtype.ext (le_antisymm
      (i.property.2 j (hi.trans (hj.symm h.symm)))
      (j.property.2 i (hj.trans (hi.symm h.symm)))))).elim

end Rank2.Forest.Graph

