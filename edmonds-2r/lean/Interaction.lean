import Std

/-!
# The combinatorial implication in the rank-two transfer argument

Lean 4.28, standard library only.

A finite vertex set is enumerated by a list without duplicates.  All tests
depend only on membership predicates, so reordering a list is harmless.
`N (support S)` means that the scalar transfer restricted to S is nonzero.
`E (support W) i j` means that the directed interaction i → j is nonzero
after eliminating W by independent indeterminates.  The empty list stands
for the initial centre.

The matrix-algebra inputs are explicit fields of `Rules`.
`EliminationLaws.toRules` separates general elimination facts from the
local algebra on a single residual system.  The finite combinatorics,
including the two minimizations and the six-vertex Ramsey argument, are
proved here.  A final section proves bounded progress under an explicit
regular-specialization hypothesis.  The file does not formalize the
resolvent, interpolation, or matrix-rank identities.
-/

set_option autoImplicit false

namespace RankTwo.Interaction

universe u
variable {V : Type u}

/-- The characteristic predicate of a finite list of vertices. -/
def support (S : List V) : V → Prop := fun x => x ∈ S

/-- Scalar nonvanishing and interaction nonvanishing are different tests. -/
abbrev Scalar (V : Type u) := (V → Prop) → Prop
abbrev Edges (V : Type u) := (V → Prop) → V → V → Prop

theorem support_perm {S T : List V} (p : S.Perm T) : support S = support T :=
  funext fun _ => propext p.mem_iff

/-- Every scalar restriction supported on T vanishes. -/
def ZeroOn (N : Scalar V) (T : List V) : Prop :=
  ∀ U : List V, U.Nodup → U ⊆ T → ¬ N (support U)

/-- A triangle in the specified orientation.  In the applications the
zero/nonzero pattern of the three pairs is symmetric. -/
def Triangle (G : V → V → Prop) (i j k : V) : Prop :=
  G i j ∧ G i k ∧ G j k

def Independent (G : V → V → Prop) (i j k : V) : Prop :=
  ¬ G i j ∧ ¬ G i k ∧ ¬ G j k

def TriangleFree (G : V → V → Prop) (S : List V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
    i ≠ j → i ≠ k → j ≠ k → ¬ Triangle G i j k

/-- The explicit algebraic premises, applied after any prior elimination R.

* `persists` is specialization of eliminated indeterminates back to zero.
* `reverse` is the two-variable coefficient identity when the scalar is zero.
* `triple` is the three-vertex consequence of the pair-and-triangle lemma.
* `emptyStep` uses invariance of the input lines for upper triangular blocks.
* `pairStep` is the two-mediator instance of the independent-vertices lemma.
  The shifted tests in this premise, including elimination of endpoint j,
  will follow from minimizing the number of eliminated vertices over ALL pairs.
-/
structure Rules (N : Scalar V) (E : Edges V) : Prop where
  persists : ∀ {R : List V} {i j : V},
    (i :: j :: R).Nodup →
    E (support []) i j → E (support R) i j
  reverse : ∀ {R : List V} {i j : V},
    (i :: j :: R).Nodup → ZeroOn N (i :: j :: R) →
    E (support R) i j → E (support R) j i
  triple : ∀ {R : List V} {i j k : V},
    (i :: j :: k :: R).Nodup →
    ZeroOn N (i :: j :: R) → ZeroOn N (i :: k :: R) →
    ZeroOn N (j :: k :: R) →
    (Triangle (E (support R)) i j k ∨ Independent (E (support R)) i j k) →
    ¬ N (support (i :: j :: k :: R))
  emptyStep : ∀ {R : List V} {i j k : V},
    (i :: j :: k :: R).Nodup → ZeroOn N (i :: j :: k :: R) →
    Independent (E (support R)) i j k →
    ¬ E (support (k :: R)) i j
  pairStep : ∀ {R : List V} {i j k l : V},
    (i :: j :: k :: l :: R).Nodup → ZeroOn N (i :: j :: k :: l :: R) →
    ¬ E (support R) i j → ¬ E (support R) k l →
    E (support R) k j → E (support R) l j →
    (E (support R) k i ↔ E (support R) l i) →
    ¬ E (support (k :: R)) i j → ¬ E (support (l :: R)) i j →
    ¬ E (support (j :: R)) k l → ¬ E (support (j :: R)) l k →
    ¬ E (support (k :: l :: R)) i j

/-!
## Deriving the combinatorial premises from elimination

The original scalar and the residual scalar are kept separate. In particular,
the interaction tests in the local lemma are made on a *zero residual
transfer*. This section spells out why such tests are available inside an
arbitrary proper restriction of a minimal scalar witness.
-/

/-- Nonvanishing of a residual scalar after eliminating R. -/
abbrev Residual (V : Type u) := (V → Prop) → Scalar V

/-- Composition of eliminations corresponds to taking their union. -/
def after (E : Edges V) (R : List V) : Edges V :=
  fun T => E (fun i => T i ∨ i ∈ R)

theorem after_append (E : Edges V) (R T : List V) :
    after E R (support T) = E (support (T ++ R)) := by
  have h : (fun i => support T i ∨ i ∈ R) = support (T ++ R) :=
    funext fun _ => propext List.mem_append.symm
  exact congrArg E h

/-- The two general elimination facts. The scalar equivalence is required
only in the zero-constant case. Initial edges persist by specialization. -/
structure EliminationLaws (N : Scalar V) (D : Residual V) (E : Edges V) : Prop where
  transfer : ∀ {R T : List V}, (T ++ R).Nodup → ¬ N (support R) →
    (D (support R) (support T) ↔ N (support (T ++ R)))
  persists : ∀ {R : List V} {i j : V}, (i :: j :: R).Nodup →
    E (support []) i j → E (support R) i j

/-- Laws on a *single* residual transfer with vertices outside R.
No scalar vanishing on the entire original system is assumed.  In this
structure M is the residual scalar and F tests further interactions. -/
structure LocalLaws (R : List V) (M : Scalar V) (F : Edges V) : Prop where
  reverse : ∀ {i j : V}, (i :: j :: R).Nodup → ¬ M (support [i,j]) →
    F (support []) i j → F (support []) j i
  triple : ∀ {i j k : V}, (i :: j :: k :: R).Nodup →
    ¬ M (support [i,j]) → ¬ M (support [i,k]) → ¬ M (support [j,k]) →
    (Triangle (F (support [])) i j k ∨ Independent (F (support [])) i j k) →
    ¬ M (support [i,j,k])
  emptyStep : ∀ {i j k : V}, (i :: j :: k :: R).Nodup →
    ¬ M (support [i,j,k]) → Independent (F (support [])) i j k →
    ¬ F (support [k]) i j
  pairStep : ∀ {i j k l : V}, (i :: j :: k :: l :: R).Nodup →
    ¬ M (support [i,j,k,l]) →
    ¬ F (support []) i j → ¬ F (support []) k l →
    F (support []) k j → F (support []) l j →
    (F (support []) k i ↔ F (support []) l i) →
    ¬ F (support [k]) i j → ¬ F (support [l]) i j →
    ¬ F (support [j]) k l → ¬ F (support [j]) l k →
    ¬ F (support [k,l]) i j

section Bridge

variable {N : Scalar V} {D : Residual V} {E : Edges V}

theorem EliminationLaws.residualZero (elim : EliminationLaws N D E)
    {R T : List V} (nd : (T ++ R).Nodup) (zero : ZeroOn N (T ++ R)) :
    ¬ D (support R) (support T) := by
  have z := zero R (List.nodup_append.mp nd).2.1 (List.subset_append_right T R)
  exact fun h => zero _ nd (List.Subset.refl _) ((elim.transfer nd z).mp h)

/-- A bridge from elimination and local algebra to the precise hypotheses
of the combinatorial argument. -/
theorem EliminationLaws.toRules (elim : EliminationLaws N D E)
    (laws : ∀ R : List V, R.Nodup → LocalLaws R (D (support R)) (after E R)) :
    Rules N E := by
  refine ⟨elim.persists, ?_, ?_, ?_, ?_⟩
  · intro R i j nd zero
    have h := (laws R ((List.nodup_append (l₁ := [i,j]) (l₂ := R)).mp nd).2.1).reverse
      nd (elim.residualZero (T := [i,j]) (R := R) nd zero)
    simpa only [after_append, List.nil_append] using h
  · intro R i j k nd zij zik zjk shape
    have nij : (i :: j :: R).Nodup :=
      (((List.sublist_cons_self k R).cons₂ j).cons₂ i).nodup nd
    have nik : (i :: k :: R).Nodup :=
      ((List.sublist_cons_self j (k :: R)).cons₂ i).nodup nd
    have njk := (List.nodup_cons.mp nd).2
    have nr := ((List.nodup_append (l₁ := [i,j]) (l₂ := R)).mp nij).2.1
    have z := zij R nr (List.subset_append_right [i,j] R)
    have h := (laws R nr).triple nd
      (elim.residualZero (T := [i,j]) (R := R) nij zij)
      (elim.residualZero (T := [i,k]) (R := R) nik zik)
      (elim.residualZero (T := [j,k]) (R := R) njk zjk)
      (by simpa only [after_append, List.nil_append] using shape)
    exact fun x => h ((elim.transfer (T := [i,j,k]) (R := R) nd z).mpr x)
  · intro R i j k nd zero
    have nr := ((List.nodup_append (l₁ := [i,j,k]) (l₂ := R)).mp nd).2.1
    have h := (laws R nr).emptyStep nd
      (elim.residualZero (T := [i,j,k]) (R := R) nd zero)
    simpa only [after_append, List.cons_append, List.nil_append] using h
  · intro R i j k l nd zero
    have nr := ((List.nodup_append (l₁ := [i,j,k,l]) (l₂ := R)).mp nd).2.1
    have h := (laws R nr).pairStep nd
      (elim.residualZero (T := [i,j,k,l]) (R := R) nd zero)
    simpa only [after_append, List.cons_append, List.nil_append] using h

end Bridge

/-- A nonzero scalar restriction of minimum cardinality within itself. -/
structure MinimalScalar (N : Scalar V) (S : List V) : Prop where
  nd : S.Nodup
  nz : N (support S)
  minimal : ∀ T : List V, T.Nodup → T ⊆ S → T.length < S.length → ¬ N (support T)

/-- A previously absent directed interaction exposed by W, inside S. -/
structure Exposure (E : Edges V) (S W : List V) (i j : V) : Prop where
  nd : (i :: j :: W).Nodup
  inside : i :: j :: W ⊆ S
  absent : ¬ E (support []) i j
  found : E (support W) i j

/-- A length-minimal witness is obtained by ordinary strong induction.
No decidability of the predicate P is assumed. -/
private theorem minLength (P : List V → Prop) (h : ∃ T, P T) :
    ∃ S, P S ∧ ∀ U, P U → S.length ≤ U.length := by
  classical
  have aux (n : Nat) : (∃ T, P T ∧ T.length = n) →
      ∃ S, P S ∧ ∀ U, P U → S.length ≤ U.length := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨S, hS, hs⟩
      by_cases small : ∃ T, P T ∧ T.length < n
      · obtain ⟨T, hT, ht⟩ := small
        exact ih T.length ht ⟨T, hT, rfl⟩
      · refine ⟨S, hS, ?_⟩
        intro U hU
        rw [hs]
        exact Nat.le_of_not_gt (fun ht => small ⟨U, hU, ht⟩)
  obtain ⟨T, hT⟩ := h
  exact aux T.length ⟨T, hT, rfl⟩

private theorem length_of_subset {S T : List V} (nd : S.Nodup) (sub : S ⊆ T) :
    S.length ≤ T.length := by
  classical
  induction S generalizing T with
  | nil => exact Nat.zero_le _
  | cons x S ih =>
    obtain ⟨hx, hS⟩ := List.nodup_cons.mp nd
    obtain ⟨ht, hsub⟩ := List.cons_subset.mp sub
    have hs : S ⊆ T.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro he
        exact hx (he ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub hy)
    have hle := ih hS hs
    have hpos := List.length_pos_iff_exists_mem.mpr ⟨x, ht⟩
    rw [List.length_erase_of_mem ht] at hle
    simp only [List.length_cons]
    omega

private theorem MinimalScalar.zero {N : Scalar V} {S T : List V}
    (h : MinimalScalar N S) (sub : T ⊆ S) (lt : T.length < S.length) :
    ZeroOn N T := by
  intro U nu hu
  exact h.minimal U nu (List.Subset.trans hu sub)
    (Nat.lt_of_le_of_lt (length_of_subset nu hu) lt)

private theorem threeMembers {S : List V} (nd : S.Nodup) (h : 3 ≤ S.length) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  match S with
  | [] | [_] | [_, _] => simp at h
  | i :: j :: k :: rest =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    exact ⟨i, by simp, j, by simp, k, by simp, nd.1.1, nd.1.2.1, nd.2.1.1⟩

private theorem filter_counts (S : List V) (p : V → Bool) :
    (S.filter p).length + (S.filter fun x => !(p x)).length = S.length := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    cases h : p x <;> simp [List.filter, h] <;> omega

/-- The six-vertex Ramsey argument, proved directly by separating neighbors
of a single vertex from its nonneighbors. -/
theorem independentTriple {G : V → V → Prop} {S : List V}
    (nd : S.Nodup) (big : 6 ≤ S.length) (free : TriangleFree G S) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Independent G i j k := by
  classical
  cases S with
  | nil => simp at big
  | cons x R =>
    obtain ⟨hx, nr⟩ := List.nodup_cons.mp nd
    let p : V → Bool := fun y => decide (G x y)
    have split := filter_counts R p
    simp only [List.length_cons] at big
    by_cases many : 3 ≤ (R.filter p).length
    · obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ :=
        threeMembers (List.filter_sublist.nodup nr) many
      have unpack (y : V) (hy : y ∈ R.filter p) :
          y ∈ x :: R ∧ x ≠ y ∧ G x y := by
        obtain ⟨hyr, hyx⟩ := List.mem_filter.mp hy
        exact ⟨List.mem_cons_of_mem x hyr, fun he => hx (he.symm ▸ hyr),
          by simpa [p] using hyx⟩
      obtain ⟨hi', xi, gi⟩ := unpack i hi
      obtain ⟨hj', xj, gj⟩ := unpack j hj
      obtain ⟨hk', xk, gk⟩ := unpack k hk
      have no (u v : V) (hu : u ∈ x :: R) (hv : v ∈ x :: R)
          (xu : x ≠ u) (xv : x ≠ v) (uv : u ≠ v)
          (gu : G x u) (gv : G x v) : ¬ G u v :=
        fun edge => free x List.mem_cons_self u hu v hv xu xv uv ⟨gu, gv, edge⟩
      exact ⟨i, hi', j, hj', k, hk', hij, hik, hjk,
        no i j hi' hj' xi xj hij gi gj, no i k hi' hk' xi xk hik gi gk,
        no j k hj' hk' xj xk hjk gj gk⟩
    · let q : V → Bool := fun y => !(p y)
      have many' : 3 ≤ (R.filter q).length := by unfold q; omega
      obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ :=
        threeMembers (List.filter_sublist.nodup nr) many'
      have unpack (y : V) (hy : y ∈ R.filter q) :
          y ∈ x :: R ∧ x ≠ y ∧ ¬ G x y := by
        obtain ⟨hyr, hyx⟩ := List.mem_filter.mp hy
        exact ⟨List.mem_cons_of_mem x hyr, fun he => hx (he.symm ▸ hyr),
          by simpa [q, p] using hyx⟩
      obtain ⟨hi', xi, gi⟩ := unpack i hi
      obtain ⟨hj', xj, gj⟩ := unpack j hj
      obtain ⟨hk', xk, gk⟩ := unpack k hk
      by_cases ij : G i j
      · by_cases ik : G i k
        · have jk : ¬ G j k := fun edge => free i hi' j hj' k hk' hij hik hjk ⟨ij, ik, edge⟩
          exact ⟨x, List.mem_cons_self, j, hj', k, hk', xj, xk, hjk, gj, gk, jk⟩
        · exact ⟨x, List.mem_cons_self, i, hi', k, hk', xi, xk, hik, gi, gk, ik⟩
      · exact ⟨x, List.mem_cons_self, i, hi', j, hj', xi, xj, hij, gi, gj, ij⟩

section FiniteSupport

variable {N : Scalar V} {E : Edges V} {S W : List V} {i j : V}

/-- Place any chosen pair at the head of a duplicate-free list. -/
private theorem frontPair {A : List V} {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (xy : x ≠ y) : ∃ R, A.Perm (x :: y :: R) := by
  classical
  have hy' := (List.mem_erase_of_ne xy.symm).mpr hy
  exact ⟨_, (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)⟩

/-- Eliminate all other vertices.  The remaining three vertices can
form neither a clique nor an independent set. -/
private theorem leaveThree (rules : Rules N E) (minimal : MinimalScalar N S)
    {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ R : List V, S.Perm (x :: y :: z :: R) ∧
      ¬ (Triangle (E (support R)) x y z ∨ Independent (E (support R)) x y z) := by
  classical
  obtain ⟨T, perm⟩ := frontPair hx hy xy
  have hz' : z ∈ T := by
    have h := perm.mem_iff.mp hz
    simpa only [List.mem_cons, Ne.symm xz, Ne.symm yz, false_or] using h
  have p := perm.trans (((List.perm_cons_erase hz').cons y).cons x)
  let R := T.erase z
  have nr : (x :: y :: z :: R).Nodup := p.nodup minimal.nd
  have hsub := p.symm.subset
  simp only [List.cons_subset] at hsub
  have hlen : S.length = R.length + 3 := p.length_eq
  have a : ZeroOn N (x :: y :: R) :=
    minimal.zero (by simp only [List.cons_subset]; exact ⟨hx, hy, hsub.2.2.2⟩)
      (by simp only [List.length_cons]; omega)
  have b : ZeroOn N (x :: z :: R) :=
    minimal.zero (by simp only [List.cons_subset]; exact ⟨hx, hz, hsub.2.2.2⟩)
      (by simp only [List.length_cons]; omega)
  have c : ZeroOn N (y :: z :: R) :=
    minimal.zero (by simp only [List.cons_subset]; exact ⟨hy, hz, hsub.2.2.2⟩)
      (by simp only [List.length_cons]; omega)
  refine ⟨R, p, ?_⟩
  intro bad
  have nz := minimal.nz
  rw [support_perm p] at nz
  exact rules.triple nr a b c bad nz

/-- Lemma 3 of the manuscript.  It is the scalar support which must
first be minimized.  An arbitrary new interaction need not have a
short exposing set. -/
theorem minimalScalarRestriction (rules : Rules N E)
    (minimal : MinimalScalar N S) (big : 6 ≤ S.length) :
    TriangleFree (E (support [])) S ∧
    ∃ W : List V, ∃ i j : V, Exposure E S W i j ∧ W.length + 3 ≤ S.length := by
  classical
  have free : TriangleFree (E (support [])) S := by
    intro x hx y hy z hz xy xz yz tri
    obtain ⟨R, p, no⟩ := leaveThree rules minimal hx hy hz xy xz yz
    have nd := p.nodup minimal.nd
    have a : (x :: y :: R).Nodup :=
      (((List.sublist_cons_self z R).cons₂ y).cons₂ x).nodup nd
    have b : (x :: z :: R).Nodup :=
      ((List.sublist_cons_self y (z :: R)).cons₂ x).nodup nd
    have c : (y :: z :: R).Nodup := (List.nodup_cons.mp nd).2
    exact no (.inl ⟨rules.persists a tri.1, rules.persists b tri.2.1,
      rules.persists c tri.2.2⟩)
  refine ⟨free, ?_⟩
  obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz, ind⟩ :=
    independentTriple minimal.nd big free
  obtain ⟨R, p, no⟩ := leaveThree rules minimal hx hy hz xy xz yz
  have nd := p.nodup minimal.nd
  have tail := p.symm.subset
  simp only [List.cons_subset] at tail
  have size : S.length = R.length + 3 := p.length_eq
  by_cases a : E (support R) x y
  · have nxy : (x :: y :: R).Nodup :=
      (((List.sublist_cons_self z R).cons₂ y).cons₂ x).nodup nd
    exact ⟨R, x, y, ⟨nxy, by simp only [List.cons_subset]; exact ⟨hx, hy, tail.2.2.2⟩,
      ind.1, a⟩, Nat.le_of_eq size.symm⟩
  by_cases b : E (support R) x z
  · have nxz : (x :: z :: R).Nodup :=
      ((List.sublist_cons_self y (z :: R)).cons₂ x).nodup nd
    exact ⟨R, x, z, ⟨nxz, by simp only [List.cons_subset]; exact ⟨hx, hz, tail.2.2.2⟩,
      ind.2.1, b⟩, Nat.le_of_eq size.symm⟩
  have c : E (support R) y z :=
    Classical.byContradiction fun h => no (.inr ⟨a, b, h⟩)
  exact ⟨R, y, z, ⟨(List.nodup_cons.mp nd).2,
    by simp only [List.cons_subset]; exact tail.2, ind.2.2, c⟩, Nat.le_of_eq size.symm⟩

/-- The exposed pair and W are chosen together, over the fixed scalar
support S.  The spare vertex ensures that every scalar test in the
local argument is made inside a proper restriction of S. -/
structure LeastExposure (E : Edges V) (S W : List V) (i j : V) : Prop
    extends Exposure E S W i j where
  spare : W.length + 3 ≤ S.length
  least : ∀ {A : List V} {x y : V}, Exposure E S A x y → W.length ≤ A.length

/-- Every smaller elimination preserves the entire interaction pattern
among the remaining vertices, even for pairs other than i,j. -/
private theorem LeastExposure.earlier (h : LeastExposure E S W i j)
    (rules : Rules N E) {x y : V} {R : List V} (nd : (x :: y :: R).Nodup)
    (sub : x :: y :: R ⊆ S) (small : R.length < W.length) :
    E (support R) x y ↔ E (support []) x y := by
  refine ⟨?_, rules.persists nd⟩
  intro e
  exact Classical.byContradiction fun absent =>
    Nat.not_le_of_gt small (h.least (A := R) (x := x) (y := y) ⟨nd, sub, absent, e⟩)

private theorem initialReverse (rules : Rules N E) (minimal : MinimalScalar N S)
    (big : 3 ≤ S.length) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y) :
    E (support []) x y → E (support []) y x := by
  apply rules.reverse (by simp [xy])
  apply minimal.zero
  · simp only [List.cons_subset]
    exact ⟨hx, hy, fun _ hz => False.elim (List.not_mem_nil hz)⟩
  · simp only [List.length_cons, List.length_nil]; omega

private theorem LeastExposure.swap (h : LeastExposure E S W i j)
    (rules : Rules N E) (minimal : MinimalScalar N S) :
    LeastExposure E S W j i := by
  have rooms := h.spare
  have both := h.inside
  have nd := h.nd
  have zero : ZeroOn N (i :: j :: W) :=
    minimal.zero both (by simp only [List.length_cons]; omega)
  have swapped : (i :: j :: W).Perm (j :: i :: W) := List.Perm.swap j i W
  have abs : ¬ E (support []) j i := by
    simp only [List.cons_subset] at both
    have ji : j ≠ i := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    exact fun found => h.absent
      (initialReverse rules minimal (by omega) both.2.1 both.1 ji found)
  exact ⟨⟨swapped.nodup nd, List.Subset.trans swapped.symm.subset h.inside, abs,
    rules.reverse h.nd zero h.found⟩, rooms, h.least⟩

/-- The type adjacent to neither endpoint is impossible. -/
private theorem LeastExposure.cover (h : LeastExposure E S W i j)
    (rules : Rules N E) (minimal : MinimalScalar N S) {k : V} (hk : k ∈ W) :
    E (support []) k i ∨ E (support []) k j := by
  classical
  have p := List.perm_cons_erase hk
  let R := W.erase k
  have size : W.length = R.length + 1 := p.length_eq
  have room := h.spare
  have z := (p.cons j).cons i
  have nd : (i :: j :: k :: R).Nodup := z.nodup h.nd
  have sub : i :: j :: k :: R ⊆ S := List.Subset.trans z.symm.subset h.inside
  have zero : ZeroOn N (i :: j :: k :: R) :=
    minimal.zero sub (by simp only [List.length_cons]; omega)
  have found := h.found
  rw [support_perm p] at found
  have small : R.length < W.length := by omega
  have base : 3 ≤ S.length := by omega
  have n := nd
  have u := sub
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  simp only [List.cons_subset] at u
  by_cases ki : E (support []) k i
  · exact .inl ki
  by_cases kj : E (support []) k j
  · exact .inr kj
  have ij : ¬ E (support R) i j := by
    intro y
    exact h.absent ((h.earlier rules (x := i) (y := j) (R := R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) small).mp y)
  have ik : ¬ E (support R) i k := by
    intro y
    apply ki
    apply initialReverse rules minimal base u.1 u.2.2.1 n.1.2.1
    exact (h.earlier rules (x := i) (y := k) (R := R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) small).mp y
  have jk : ¬ E (support R) j k := by
    intro y
    apply kj
    apply initialReverse rules minimal base u.2.1 u.2.2.1 n.2.1.1
    exact (h.earlier rules (x := j) (y := k) (R := R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) small).mp y
  exact False.elim (rules.emptyStep nd zero ⟨ij, ik, jk⟩ found)

/-- Two different mediators with common neighbor j cannot have the
same adjacency status to i.  Eliminate the others first. -/
private theorem LeastExposure.noRepeatedAtRight (h : LeastExposure E S W i j)
    (rules : Rules N E) (minimal : MinimalScalar N S)
    (free : TriangleFree (E (support [])) S) {k l : V}
    (hk : k ∈ W) (hl : l ∈ W) (kl : k ≠ l)
    (kj : E (support []) k j) (lj : E (support []) l j)
    (alike : E (support []) k i ↔ E (support []) l i) : False := by
  obtain ⟨R, p⟩ := frontPair hk hl kl
  have size : W.length = R.length + 2 := p.length_eq
  have room := h.spare
  have z := (p.cons j).cons i
  have nd : (i :: j :: k :: l :: R).Nodup := z.nodup h.nd
  have sub : i :: j :: k :: l :: R ⊆ S := List.Subset.trans z.symm.subset h.inside
  have zero : ZeroOn N (i :: j :: k :: l :: R) :=
    minimal.zero sub (by simp only [List.length_cons]; omega)
  have found := h.found
  rw [support_perm p] at found
  have n := nd
  have u := sub
  simp only [List.nodup_cons, List.mem_cons, not_or] at n
  simp only [List.cons_subset] at u
  have absent : ¬ E (support []) k l := by
    intro e
    exact free k u.2.2.1 l u.2.2.2.1 j u.2.1 kl
      (Ne.symm n.2.1.1) (Ne.symm n.2.1.2.1) ⟨e, kj, lj⟩
  have other : ¬ E (support []) l k := fun e =>
    absent (initialReverse rules minimal (by omega) u.2.2.2.1 u.2.2.1 kl.symm e)
  have initial : ¬ E (support R) i j := fun e =>
    h.absent ((h.earlier rules (x := i) (y := j) (R := R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) (by omega)).mp e)
  have independent : ¬ E (support R) k l := fun e =>
    absent ((h.earlier rules (x := k) (y := l) (R := R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) (by omega)).mp e)
  have edgeK : E (support R) k j :=
    rules.persists (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind) kj
  have edgeL : E (support R) l j :=
    rules.persists (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind) lj
  have same : E (support R) k i ↔ E (support R) l i := by
    have a := h.earlier rules (x := k) (y := i) (R := R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) (by omega)
    have b := h.earlier rules (x := l) (y := i) (R := R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) (by omega)
    exact a.trans (alike.trans b.symm)
  -- These are the four shifted tests in the two-mediator local lemma.
  -- The last two use j as a shift, which changes the target pair.
  have shiftK : ¬ E (support (k :: R)) i j := fun e =>
    h.absent ((h.earlier rules (x := i) (y := j) (R := k :: R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) (by simp only [List.length_cons]; omega)).mp e)
  have shiftL : ¬ E (support (l :: R)) i j := fun e =>
    h.absent ((h.earlier rules (x := i) (y := j) (R := l :: R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) (by simp only [List.length_cons]; omega)).mp e)
  have shiftJ : ¬ E (support (j :: R)) k l := fun e =>
    absent ((h.earlier rules (x := k) (y := l) (R := j :: R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) (by simp only [List.length_cons]; omega)).mp e)
  have shiftJ' : ¬ E (support (j :: R)) l k := fun e =>
    other ((h.earlier rules (x := l) (y := k) (R := j :: R)
      (by simp only [List.nodup_cons, List.mem_cons, not_or]; grind)
      (by simp only [List.cons_subset]; grind) (by simp only [List.length_cons]; omega)).mp e)
  exact rules.pairStep nd zero initial independent edgeK edgeL same
    shiftK shiftL shiftJ shiftJ' found

/-- The orientation of the interaction is immaterial on the zero scalar
restriction.  This is where the two directions of the target are linked. -/
private theorem LeastExposure.typesDiffer (h : LeastExposure E S W i j)
    (rules : Rules N E) (minimal : MinimalScalar N S)
    (free : TriangleFree (E (support [])) S) {k l : V}
    (hk : k ∈ W) (hl : l ∈ W) (kl : k ≠ l) :
    ¬ ((E (support []) k i ↔ E (support []) l i) ∧
       (E (support []) k j ↔ E (support []) l j)) := by
  rintro ⟨sameI, sameJ⟩
  rcases h.cover rules minimal hk with ki | kj
  · exact (h.swap rules minimal).noRepeatedAtRight rules minimal free
      hk hl kl ki (sameI.mp ki) sameJ
  · exact h.noRepeatedAtRight rules minimal free hk hl kl kj (sameJ.mp kj) sameI

private theorem atMostThreeColors {A : List V} (nd : A.Nodup) (f : V → Nat)
    (bounded : ∀ x ∈ A, f x < 3)
    (different : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x ≠ f y) :
    A.length ≤ 3 := by
  have pairwise : List.Pairwise (fun x y => f x ≠ f y) A :=
    List.Pairwise.imp_of_mem (fun {x y} hx hy hne => different x hx y hy hne)
      (show List.Pairwise (· ≠ ·) A from nd)
  have nm : (A.map f).Nodup :=
    List.Pairwise.map (S := fun a b => a ≠ b) f (fun _ _ ne => ne) pairwise
  have sub : A.map f ⊆ List.range 3 := by
    intro a ha
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp ha
    rw [← eq]
    exact List.mem_range.mpr (bounded x hx)
  simpa only [List.length_map, List.length_range] using length_of_subset nm sub

/-- The three remaining types are: i alone, j alone, both. -/
theorem LeastExposure.three (h : LeastExposure E S W i j)
    (rules : Rules N E) (minimal : MinimalScalar N S)
    (free : TriangleFree (E (support [])) S) :
    W.length ≤ 3 := by
  classical
  let G := E (support [])
  let color (k : V) := if G k i then (if G k j then 2 else 0) else 1
  have nd := (List.nodup_cons.mp (List.nodup_cons.mp h.nd).2).2
  apply atMostThreeColors nd color
  · intro k _
    unfold color
    split
    · split <;> decide
    · decide
  · intro k hk l hl kl eq
    have a : G k i ∨ G k j := h.cover rules minimal hk
    have b : G l i ∨ G l j := h.cover rules minimal hl
    have bad : (G k i ↔ G l i) ∧ (G k j ↔ G l j) := by
      by_cases ki : G k i <;> by_cases kj : G k j <;>
        by_cases li : G l i <;> by_cases lj : G l j <;>
        simp [color, ki, kj, li, lj] at a b eq ⊢
    exact h.typesDiffer rules minimal free hk hl kl bad

/-- Theorem 5 of the manuscript.  A nonzero scalar transfer has a
nonzero restriction to at most five vertices, or some missing directed
interaction can be exposed by shifting at most three OTHER vertices.
The second conclusion alone makes no claim about the scalar transfer. -/
theorem localAlternative (rules : Rules N E) {A : List V}
    (nd : A.Nodup) (nz : N (support A)) :
    (∃ T : List V, T.Nodup ∧ T ⊆ A ∧ T.length ≤ 5 ∧ N (support T)) ∨
    (∃ W : List V, ∃ i j : V, Exposure E A W i j ∧ W.length ≤ 3) := by
  -- First minimization: scalar nonvanishing, restricted to A.
  let good (U : List V) := U.Nodup ∧ U ⊆ A ∧ N (support U)
  obtain ⟨S, ⟨sn, ss, sz⟩, low⟩ :=
    minLength good ⟨A, nd, List.Subset.refl A, nz⟩
  by_cases small : S.length ≤ 5
  · exact .inl ⟨S, sn, ss, small, sz⟩
  have minimal : MinimalScalar N S := by
    refine ⟨sn, sz, ?_⟩
    intro T nt sub lt found
    exact Nat.not_le_of_gt lt (low T ⟨nt, sub.trans ss, found⟩)
  obtain ⟨free, W₀, i₀, j₀, old, room⟩ :=
    minimalScalarRestriction rules minimal (by omega)
  -- Second minimization: number of shifts over all directed pairs in S.
  let grows (U : List V) := ∃ x y : V, Exposure E S U x y
  obtain ⟨W, ⟨i, j, event⟩, least⟩ := minLength grows ⟨W₀, i₀, j₀, old⟩
  have bound : W.length ≤ W₀.length := least W₀ ⟨i₀, j₀, old⟩
  have chosen : LeastExposure E S W i j :=
    ⟨event, by omega, fun {T x y} e => least T ⟨x, y, e⟩⟩
  have lifted : Exposure E A W i j :=
    ⟨event.nd, event.inside.trans ss, event.absent, event.found⟩
  exact .inr ⟨W, i, j, lifted, chosen.three rules minimal free⟩

/-- The logical stopping rule used in the search algorithm. -/
theorem zeroOfNoSmallWitness (rules : Rules N E) {A : List V}
    (nd : A.Nodup)
    (noScalar : ∀ T : List V, T.Nodup → T ⊆ A → T.length ≤ 5 → ¬ N (support T))
    (noEdge : ∀ W : List V, ∀ i j : V, W.length ≤ 3 → ¬ Exposure E A W i j) :
    ¬ N (support A) := by
  intro nz
  rcases localAlternative rules nd nz with ⟨T, nt, sub, len, value⟩ | ⟨U, x, y, e, len⟩
  · exact noScalar T nt sub len value
  · exact noEdge U x y len e


/-- The finite-support theorem with the two independent sets of algebraic
premises exposed.  In particular, all calls to the local lemmas arise
after a legitimate elimination and the required scalar zeros have been
derived from minimality. -/
theorem localAlternativeAfterElimination {D : Residual V}
    (elim : EliminationLaws N D E)
    (laws : ∀ R : List V, R.Nodup → LocalLaws R (D (support R)) (after E R))
    {A : List V} (nd : A.Nodup) (nz : N (support A)) :
    (∃ T : List V, T.Nodup ∧ T ⊆ A ∧ T.length ≤ 5 ∧ N (support T)) ∨
    (∃ W : List V, ∃ i j : V, Exposure E A W i j ∧ W.length ≤ 3) :=
  localAlternative (elim.toRules laws) nd nz

end FiniteSupport

/-!
## Bounded progress after activation

The next statements isolate the finite part of the search.  Realizing an
exposed interaction by a regular specialization is a separate hypothesis.
The path bound is on the number of successful changes of centre.
-/

section Search

universe v
variable {X : Type v} {A : List V}

/-- A measurable change of centre between two active systems. -/
structure Increase (A : List V) (E F : Edges V) : Prop where
  keep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → E (support []) i j → F (support []) i j
  add : ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ ¬ E (support []) i j ∧ F (support []) i j

private noncomputable def orderedPairs (A : List V) : List (V × V) := by
  classical
  exact A.flatMap (fun x => (A.erase x).map (Prod.mk x))

private theorem countPairs (A : List V) :
    (orderedPairs A).length = A.length * (A.length - 1) := by
  classical
  unfold orderedPairs
  rw [List.length_flatMap]
  have h : A.map (fun x => ((A.erase x).map (Prod.mk x)).length) =
      A.map (fun _ => A.length - 1) := by
    apply List.map_congr_left
    intro x hx
    rw [List.length_map, List.length_erase_of_mem hx]
  rw [h, List.map_const', List.sum_replicate_nat]

private theorem pairMembership (nd : A.Nodup) (i j : V) :
    (i,j) ∈ orderedPairs A ↔ i ∈ A ∧ j ∈ A ∧ i ≠ j := by
  classical
  unfold orderedPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hp⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hp
    cases he
    refine ⟨hx, List.erase_subset hy, ?_⟩
    intro h
    cases h
    exact nd.not_mem_erase hy
  · rintro ⟨hi, hj, ij⟩
    exact ⟨i, hi, List.mem_map.mpr ⟨j, (List.mem_erase_of_ne ij.symm).mpr hj, rfl⟩⟩

private noncomputable def missingTest (E : Edges V) (q : V × V) : Bool := by
  classical
  exact decide (¬ E (support []) q.1 q.2)

/-- Remaining directed pairs available for strict progress. -/
noncomputable def missing (A : List V) (E : Edges V) : Nat :=
  ((orderedPairs A).filter (missingTest E)).length

theorem missingBound (A : List V) (E : Edges V) :
    missing A E ≤ A.length * (A.length - 1) := by
  rw [← countPairs]
  exact List.length_filter_le _ _

theorem Increase.drops {E F : Edges V} (p : Increase A E F) (nd : A.Nodup) :
    missing A F < missing A E := by
  classical
  have inclusion : ((orderedPairs A).filter (missingTest F)).Sublist
      ((orderedPairs A).filter (missingTest E)) := by
    have h : ((orderedPairs A).filter (missingTest E)).filter (missingTest F) =
        (orderedPairs A).filter (missingTest F) := by
      rw [List.filter_filter]
      apply List.filter_congr
      rintro ⟨i,j⟩ h
      obtain ⟨hi, hj, ij⟩ := (pairMembership nd i j).mp h
      by_cases e : E (support []) i j
      · simp [missingTest, p.keep i hi j hj ij e]
      · simp [missingTest, e]
    rw [← h]
    exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  have same := inclusion.eq_of_length_le le
  obtain ⟨i, hi, j, hj, ij, old, new⟩ := p.add
  have witness : (i,j) ∈ (orderedPairs A).filter (missingTest E) :=
    List.mem_filter.mpr ⟨(pairMembership nd i j).mpr ⟨hi, hj, ij⟩,
      by simp [missingTest, old]⟩
  rw [← same] at witness
  simpa [missingTest, new] using (List.mem_filter.mp witness).2

/-- A path of exactly n permitted changes of centre. -/
inductive Walk (step : X → X → Prop) : X → X → Nat → Prop where
  | refl (x : X) : Walk step x x 0
  | cons {x y z : X} {n : Nat} : step x y → Walk step y z n → Walk step x z (n + 1)

/-- Every permitted path respecting strict progress terminates within
m(m-1) changes of centre, irrespective of which eligible shift is taken. -/
theorem progressBound {step : X → X → Prop} {G : X → Edges V}
    (nd : A.Nodup) (grows : ∀ x y, step x y → Increase A (G x) (G y))
    {x y : X} {n : Nat} (path : Walk step x y n) :
    n ≤ A.length * (A.length - 1) := by
  apply Nat.le_trans _ (missingBound A (G x))
  induction path with
  | refl => exact Nat.zero_le _
  | @cons x y z n stepXY _ ih =>
    have lt := (grows x y stepXY).drops nd
    omega

/-- Existence of a successful small scalar test. -/
def Small (A : List V) (N : Scalar V) : Prop :=
  ∃ T : List V, T.Nodup ∧ T ⊆ A ∧ T.length ≤ 5 ∧ N (support T)

/-- The bounded search implication.  Its hypotheses isolate restriction,
the local argument in each active state, and regular specialization of
a short exposure when no scalar test has succeeded. No condition requires
a short exposure to imply global nonvanishing. -/
theorem boundedSearch {step : X → X → Prop} {M : X → Scalar V} {G : X → Edges V}
    (nd : A.Nodup)
    (restricts : ∀ x, Small A (M x) → M x (support A))
    (rules : ∀ x, Rules (M x) (G x))
    (advance : ∀ x, ¬ Small A (M x) → ∀ W : List V, ∀ i j : V,
      Exposure (G x) A W i j → W.length ≤ 3 →
      ∃ y, step x y ∧ Increase A (G x) (G y) ∧ (M x (support A) ↔ M y (support A)))
    (x : X) :
    ∃ y n, Walk step x y n ∧ n ≤ A.length * (A.length - 1) ∧
      (M x (support A) ↔ Small A (M y)) := by
  classical
  have aux (m : Nat) : ∀ u : X, missing A (G u) ≤ m →
      ∃ y n, Walk step u y n ∧ n ≤ m ∧ (M u (support A) ↔ Small A (M y)) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro u bound
      by_cases scalar : Small A (M u)
      · exact ⟨u, 0, .refl u, Nat.zero_le _, fun _ => scalar, restricts u⟩
      by_cases shift : ∃ W : List V, ∃ i j : V,
          Exposure (G u) A W i j ∧ W.length ≤ 3
      · obtain ⟨W, i, j, exp, len⟩ := shift
        obtain ⟨v, uv, inc, iffUV⟩ := advance u scalar W i j exp len
        have lt := Nat.lt_of_lt_of_le (inc.drops nd) bound
        obtain ⟨y, n, path, le, result⟩ := ih _ lt v (Nat.le_refl _)
        exact ⟨y, n + 1, .cons uv path, by omega, iffUV.trans result⟩
      · refine ⟨u, 0, .refl u, Nat.zero_le _, ?_, restricts u⟩
        intro nz
        exact (localAlternative (rules u) nd nz).resolve_right shift
  exact aux _ x (missingBound A (G x))

end Search

end RankTwo.Interaction

#print axioms RankTwo.Interaction.minimalScalarRestriction
#print axioms RankTwo.Interaction.localAlternativeAfterElimination
#print axioms RankTwo.Interaction.zeroOfNoSmallWitness
#print axioms RankTwo.Interaction.progressBound
#print axioms RankTwo.Interaction.boundedSearch
