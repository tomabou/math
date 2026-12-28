import GMP.Solver.Endpoints

/-!
# Extending a partially prescribed graphic forest

A forest with at most n-2 edges admits another edge at any
prescribed vertex. We count colors after merging endpoints.
Two leaves in a nonempty old color class of edges certify that
adding an edge between two different colors preserves acyclicity.
-/

namespace GMP.Execution.Locality.Joining

open Finset

variable {E V : Type} [DecidableEq V]

def hits (p : V × V) (x : V) : ℕ :=
  (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0)

def degree (e : E → V × V) (S : Finset E) (x : V) : ℕ :=
  ∑ i ∈ S, hits (e i) x

def Forest (e : E → V × V) (S : Finset E) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ x, degree e T x = 1

variable {e : E → V × V} {S U : Finset E}

theorem Forest.mono (h : Forest e S) (sub : U ⊆ S) : Forest e U :=
  fun T inside => h T (inside.trans sub)

theorem Forest.congr {f : E → V × V} (h : Forest e S) (eq : ∀ i ∈ S, e i = f i) :
    Forest f S := by
  intro T sub nonempty
  obtain ⟨x,leaf⟩ := h T sub nonempty
  refine ⟨x,Eq.trans ?_ leaf⟩
  exact sum_congr rfl (fun i hi => congrArg (fun z => hits z x) (eq i (sub hi)).symm)

private theorem incident {p : V × V} {x : V} (nz : hits p x ≠ 0) :
    p.1 = x ∨ p.2 = x := by
  by_contra! no
  simp [hits,no.1,no.2] at nz

private theorem other {p : V × V} {x : V} (one : hits p x = 1) :
    ∃ y, y ≠ x ∧ hits p y = 1 ∧ ∀ w, w ≠ x → w ≠ y → hits p w = 0 := by
  rcases p with ⟨u,v⟩
  by_cases a : u = x
  · subst u
    have b : v ≠ x := by intro eq; subst v; simp [hits] at one
    refine ⟨v,b,by simp [hits,b.symm],?_⟩
    intro w ix iy
    simp [hits,ix.symm,iy.symm]
  have b : v = x := by by_contra no; simp [hits,a,no] at one
  subst v
  refine ⟨u,a,by simp [hits,Ne.symm a],?_⟩
  intro w ix iy
  simp [hits,ix.symm,iy.symm]

variable [DecidableEq E]

private theorem peel {i : E} (hi : i ∈ S) (x : V) :
    degree e S x = hits (e i) x + degree e (S.erase i) x :=
  (add_sum_erase S (fun j => hits (e j) x) hi).symm

private theorem picked {x : V} (one : degree e S x = 1) :
    ∃ i ∈ S, degree e (S.erase i) x = 0 ∧ hits (e i) x = 1 := by
  have live : ∃ i ∈ S, hits (e i) x ≠ 0 := by
    by_contra! no
    have zero : degree e S x = 0 := sum_eq_zero no
    omega
  obtain ⟨i,hi,yes⟩ := live
  rw [peel hi] at one
  exact ⟨i,hi,by omega,by omega⟩

omit [DecidableEq E] in
theorem leaves (h : Forest e S) (hne : S.Nonempty) :
    ∃ x, degree e S x = 1 ∧ ∃ y, y ≠ x ∧ degree e S y = 1 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx⟩ := h S (fun _ h => h) hne
    obtain ⟨i,hi,gone,one⟩ := picked hx
    obtain ⟨y,ne,val,rest⟩ := other one
    refine ⟨x,hx,?_⟩
    rcases (S.erase i).eq_empty_or_nonempty with empty | more
    · refine ⟨y,ne,?_⟩
      rw [peel hi,empty]
      simp [degree,val]
    obtain ⟨u,hu,v,vu,hv⟩ := ih _ (erase_ssubset hi)
      (h.mono (erase_subset _ _)) more
    have keep (w : V) (hw : degree e (S.erase i) w = 1) (wy : w ≠ y) :
        ∃ z, z ≠ x ∧ degree e S z = 1 := by
      have fresh : w ≠ x := by intro eq; subst w; omega
      exact ⟨w,fresh,by rw [peel hi,hw,rest w fresh wy]⟩
    by_cases who : u = y
    · exact keep v hv (fun eq => vu (eq.trans who.symm))
    exact keep u hu who

omit [DecidableEq E] in
private theorem vertices (h : Forest e S) (hne : S.Nonempty) (A : Finset V)
    (has : ∀ i ∈ S, ∀ v, hits (e i) v ≠ 0 → v ∈ A) : S.card < A.card := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    obtain ⟨x,hx⟩ := h S (fun _ h => h) hne
    obtain ⟨i,hi,gone,one⟩ := picked hx
    have xin := has i hi x (by omega)
    have count := card_erase_add_one hi
    have shorter := card_erase_add_one xin
    rcases (S.erase i).eq_empty_or_nonempty with empty | more
    · obtain ⟨y,ne,val,_⟩ := other one
      have yin : y ∈ A.erase x := mem_erase.mpr ⟨ne,has i hi y (by omega)⟩
      have live := Finset.card_pos.mpr ⟨y,yin⟩
      rw [empty,card_empty] at count
      omega
    have inside (j : E) (hj : j ∈ S.erase i) (v : V) (yes : hits (e j) v ≠ 0) :
        v ∈ A.erase x := by
      refine mem_erase.mpr ⟨?_,has _ (mem_of_mem_erase hj) _ yes⟩
      intro eq
      subst v
      have splitSum := peel (e := e) hj x
      omega
    have less : (S.erase i).card < (A.erase x).card := by
      apply ih _ (erase_ssubset hi)
      · exact h.mono (erase_subset _ _)
      · exact more
      exact inside
    omega

omit [DecidableEq E] in
theorem capacity [Fintype V] (h : Forest e S) (hne : S.Nonempty) :
    S.card < Fintype.card V := by
  simpa using vertices h hne univ (fun _ _ _ _ => mem_univ _)

omit [DecidableEq E] in
private theorem class_leaf {c : V → V} (old : ∀ i ∈ U, c (e i).1 = c (e i).2)
    {a x : V} (one : degree e (U.filter (fun i => c (e i).1 = a)) x = 1) :
    c x = a ∧ degree e U x = 1 := by
  classical
  have ends {i} (hi : i ∈ U) (nz : hits (e i) x ≠ 0) : c x = c (e i).1 := by
    rcases incident nz with eq | eq
    · exact congrArg c eq.symm
    exact (congrArg c eq.symm).trans (old i hi).symm
  obtain ⟨i,hi,_,touch⟩ := picked one
  obtain ⟨mem,color⟩ := mem_filter.mp hi
  have label := (ends mem (by omega)).trans color
  refine ⟨label,Eq.trans ?_ one⟩
  symm
  apply sum_subset (f := fun j => hits (e j) x) (filter_subset _ _)
  intro j hj no
  by_contra hit
  exact no (mem_filter.mpr ⟨hj,(ends hj hit).symm.trans label⟩)

private theorem spared {c : V → V} {p : V × V} {x y : V} (cross : c p.1 ≠ c p.2)
    (same : c x = c y) (ne : y ≠ x) : hits p x = 0 ∨ hits p y = 0 := by
  by_contra! no
  rcases incident no.1 with a | a <;> rcases incident no.2 with b | b
  · exact ne (b.symm.trans a)
  · exact cross ((congrArg c a).trans (same.trans (congrArg c b).symm))
  · exact cross ((congrArg c b).trans (same.symm.trans (congrArg c a).symm))
  exact ne (b.symm.trans a)

theorem bridge {i : E} {c : V → V} (h : Forest e S)
    (old : ∀ j ∈ S, c (e j).1 = c (e j).2) (cross : c (e i).1 ≠ c (e i).2) :
    Forest e (insert i S) := by
  intro T sub live
  by_cases hi : i ∈ T
  · have inside : T.erase i ⊆ S := by
      intro j hj
      obtain ⟨ne,member⟩ := mem_erase.mp hj
      exact (mem_insert.mp (sub member)).resolve_left ne
    rcases (T.erase i).eq_empty_or_nonempty with empty | nonempty
    · have ne : (e i).2 ≠ (e i).1 := fun eq => cross (congrArg c eq.symm)
      exact ⟨(e i).1,by rw [peel hi,empty]; simp [degree,hits,ne]⟩
    obtain ⟨k,hk⟩ := nonempty
    let W := (T.erase i).filter (fun j => c (e j).1 = c (e k).1)
    have win : W ⊆ T.erase i := filter_subset _ _
    have wne : W.Nonempty := ⟨k,mem_filter.mpr ⟨hk,rfl⟩⟩
    have keep : ∀ j ∈ T.erase i, c (e j).1 = c (e j).2 := fun _ hj => old _ (inside hj)
    obtain ⟨x,lx,y,ne,ly⟩ := leaves (h.mono (win.trans inside)) wne
    obtain ⟨cx,hx⟩ := class_leaf keep lx
    obtain ⟨cy,hy⟩ := class_leaf keep ly
    rcases spared cross (cx.trans cy.symm) ne with free | free
    · exact ⟨x,by rw [peel hi,free,hx]⟩
    exact ⟨y,by rw [peel hi,free,hy]⟩
  exact h T (fun j hj => (mem_insert.mp (sub hj)).resolve_left
    (fun eq => hi (eq ▸ hj))) live

omit [DecidableEq E] in
theorem coloring [Fintype V] (e : E → V × V) (S : Finset E) :
    ∃ c : V → V, (∀ j ∈ S, c (e j).1 = c (e j).2) ∧
      Fintype.card V ≤ (univ.image c).card + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp⟩
  | @insert i S fresh ih =>
    obtain ⟨c,old,size⟩ := ih
    let a := c (e i).1
    let b := c (e i).2
    let d := fun v => if c v = b then a else c v
    have cover : univ.image c ⊆ insert b (univ.image d) := by
      intro w hw
      obtain ⟨v,_,rfl⟩ := mem_image.mp hw
      by_cases eq : c v = b
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨v,mem_univ _,by simp [d,eq]⟩))
    have loss := (card_le_card cover).trans (card_insert_le _ _)
    refine ⟨d,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with eq | mem
      · subst j
        simp [d,a,b]
      simp only [d,old j mem]
    rw [card_insert_of_notMem fresh]
    omega

theorem extend [Fintype V] {i : E} (h : Forest e S) (fresh : i ∉ S)
    (room : S.card + 1 < Fintype.card V) (x : V) :
    ∃ y : V, Forest (Function.update e i (x,y)) (insert i S) ∧
      Forest (Function.update e i (y,x)) (insert i S) := by
  obtain ⟨c,old,size⟩ := coloring e S
  have possible : ∃ y, c x ≠ c y := by
    by_contra! no
    have cover : univ.image c ⊆ {c x} := by
      intro w hw
      obtain ⟨v,_,rfl⟩ := mem_image.mp hw
      exact mem_singleton.mpr (no v).symm
    have bound := card_le_card cover
    rw [card_singleton] at bound
    omega
  obtain ⟨y,cross⟩ := possible
  have add (p : V × V) (far : c p.1 ≠ c p.2) :
      Forest (Function.update e i p) (insert i S) := by
    have same (j) (hj : j ∈ S) : e j = Function.update e i p j :=
      (Function.update_of_ne (show j ≠ i from fun eq => fresh (eq ▸ hj)) p e).symm
    apply bridge (c := c) (h.congr same)
    · intro j hj
      rw [← same j hj]
      exact old j hj
    rw [Function.update_self]
    exact far
  exact ⟨y,add (x,y) cross,add (y,x) cross.symm⟩

end GMP.Execution.Locality.Joining

