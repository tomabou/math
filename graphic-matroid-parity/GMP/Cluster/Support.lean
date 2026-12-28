import GMP.Cluster.Odd

/-!
# Restricting a collection of paths to a region

No shape assumption on a region is needed. The only input to the
parity argument is an upper bound on the set of its boundary vertices.
The statement for a difference of clusters requires no disjointness
of its holes.
-/

namespace GMP.Cluster

open GMP.Queries.Digit Finset

abbrev Region := ℕ → Prop

def restrict (R : Region) [DecidablePred R] (W : ℕ → Bit) (e : ℕ) : Bit :=
  if R e then W e else 0

def Border (s : Store) (N : ℕ) (R : Region) (x : ℕ) :=
  (∃ e, Valid N e ∧ touches s x e ∧ R e) ∧
  (∃ f, Valid N f ∧ touches s x f ∧ ¬ R f)

def Supported (s : Store) (N : ℕ) (B : ℕ → Prop) (W : ℕ → Bit) :=
  ∀ x, Valid (N+1) x → odd s W x ≠ 0 → B x

def Unmarked (s : Store) (N : ℕ) (R : Region) (W : ℕ → Bit) :=
  ∀ x, Valid (N+1) x → R (mark s x).1 → odd s W x = 0

def difference (s : Store) (i : ℕ) (holes : Finset ℕ) (e : ℕ) :=
  owns s i e ∧ ∀ j ∈ holes, ¬ owns s j e

def candidates (s : Store) (i : ℕ) (holes : Finset ℕ) (x : ℕ) :=
  externalAt s i x ∨ ∃ j ∈ holes, externalAt s j x

variable {s : Store} {N K H i x u v : ℕ} {W U : ℕ → Bit} {R : Region}

theorem odd_add (s : Store) (W U : ℕ → Bit) (x : ℕ) :
    odd s (fun e => W e + U e) x = odd s W x + odd s U x := by
  unfold odd
  dsimp only
  ac_rfl

theorem Unmarked.add (a : Unmarked s N R W) (b : Unmarked s N R U) :
    Unmarked s N R (fun e => W e + U e) := by
  intro x hx yes
  rw [odd_add,a x hx yes,b x hx yes,add_zero]

theorem Incidence.unmarked_path (g : Incidence s N) (hu : Valid (N+1) u)
    (hv : Valid (N+1) v) (a : ¬ R (mark s u).1) (b : ¬ R (mark s v).1) :
    Unmarked s N R (fun e => crossing s e u v) := by
  intro x hx good
  have nx : x ≠ u := fun eq => a (eq ▸ good)
  have ny : x ≠ v := fun eq => b (eq ▸ good)
  rw [g.path_odd hu hv hx]
  simp [flag,nx,ny]

theorem restrict_null (R : Region) [DecidablePred R] (null : W 0 = 0) :
    restrict R W 0 = 0 := by simp [restrict,null]

theorem Incidence.odd_eq (g : Incidence s N) (hx : Valid (N+1) x)
    (eq : W 0 = U 0) (same : ∀ e, Valid N e → touches s x e → W e = U e) :
    odd s W x = odd s U x := by
  have every (e) (he : touches s x e) : W e = U e := by
    rcases Nat.eq_zero_or_pos e with rfl | pos
    · exact eq
    exact same e ⟨pos,g.port x hx e he⟩ he
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (every _ (.inl rfl))
    (every _ (.inr (.inl rfl)))) (every _ (.inr (.inr rfl)))

theorem Incidence.restricted [DecidablePred R] (g : Incidence s N) (null : W 0 = 0)
    (unmarked : Unmarked s N R W) : Supported s N (Border s N R) (restrict R W) := by
  intro x hx ne
  constructor
  · by_contra! none
    have zero : odd s (restrict R W) x = odd s (fun _ => 0) x := by
      apply g.odd_eq hx (restrict_null R null)
      intro e he touch
      exact ite_eq_right (none e he touch)
    exact ne (by simpa [odd] using zero)
  · by_contra! all
    have same : odd s (restrict R W) x = odd s W x := by
      apply g.odd_eq hx ((restrict_null R null).trans null.symm)
      intro e he touch
      exact ite_eq_left (all e he touch)
    exact ne (same.trans (unmarked x hx (all _ (g.start _ hx) (.inl rfl))))

theorem Layout.boundary (l : Layout s N K H) (hi : Valid K i) (hx : Valid (N+1) x)
    (h : Border s N (owns s i) x) : externalAt s i x :=
  (l.frontier _ hi _ (Nat.ne_of_gt hx.1)).mpr ⟨hx,h⟩

theorem Layout.difference (l : Layout s N K H) (hi : Valid K i) (hx : Valid (N+1) x)
    {holes : Finset ℕ} (valid : ∀ j ∈ holes, Valid K j)
    (h : Border s N (Cluster.difference s i holes) x) : candidates s i holes x := by
  classical
  obtain ⟨⟨e,he,inE,base,avoid⟩,⟨f,hf,inF,out⟩⟩ := h
  by_cases present : owns s i f
  · have hit : ¬ ∀ j ∈ holes, ¬ owns s j f := fun ok => out ⟨present,ok⟩
    push Not at hit
    obtain ⟨j,hj,yes⟩ := hit
    exact .inr ⟨j,hj,l.boundary (valid j hj) hx
      ⟨⟨f,hf,inF,yes⟩,⟨e,he,inE,avoid j hj⟩⟩⟩
  exact .inl (l.boundary hi hx ⟨⟨e,he,inE,base⟩,⟨f,hf,inF,present⟩⟩)

end GMP.Cluster
