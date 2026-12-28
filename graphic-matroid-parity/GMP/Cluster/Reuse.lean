import GMP.Cluster.Support

/-!
# Restriction through several nested regions

A boundary path of a region restricts to any subregion with odd
vertices only on the new boundary. It is immaterial whether one
of its original endpoint marks happens to lie in the subregion.
-/

namespace GMP.Cluster

open GMP.Queries.Digit

def Interior (s : Store) (N : ℕ) (R : Region) (x : ℕ) :=
  ∀ e, Valid N e → touches s x e → R e

def InternalEven (s : Store) (N : ℕ) (R : Region) (W : ℕ → Bit) :=
  ∀ x, Valid (N+1) x → Interior s N R x → odd s W x = 0

variable {s : Store} {N : ℕ} {A R : Region} {W : ℕ → Bit} {u v : ℕ}

theorem Unmarked.internal (h : Unmarked s N R W) (g : Incidence s N) :
    InternalEven s N R W :=
  fun x hx inner => h x hx (inner _ (g.start _ hx) (.inl rfl))

theorem InternalEven.subset (h : InternalEven s N A W) (sub : ∀ e, Valid N e → R e → A e) :
    InternalEven s N R W :=
  fun x hx inner => h x hx (fun e he touch => sub e he (inner e he touch))

theorem Supported.internal (h : Supported s N (Border s N R) W) : InternalEven s N R W := by
  intro x hx inner
  by_contra ne
  obtain ⟨f,hf,touch,out⟩ := (h x hx ne).2
  exact out (inner _ hf touch)

theorem Incidence.boundary_path (g : Incidence s N) (hu : Valid (N+1) u)
    (hv : Valid (N+1) v) (a : Border s N A u) (b : Border s N A v) :
    Supported s N (Border s N A) (fun e => crossing s e u v) := by
  intro x hx ne
  by_cases left : x = u
  · exact left.symm ▸ a
  by_cases right : x = v
  · exact right.symm ▸ b
  exact (ne (by simp [g.path_odd hu hv hx,flag,left,right])).elim

theorem InternalEven.restrict (h : InternalEven s N R W) [DecidablePred R]
    (g : Incidence s N) (null : W 0 = 0) :
    Supported s N (Border s N R) (Cluster.restrict R W) := by
  intro x hx ne
  constructor
  · by_contra! none
    have zero : odd s (Cluster.restrict R W) x = odd s (fun _ => 0) x := by
      apply g.odd_eq hx (restrict_null R null)
      intro e he touch
      exact ite_eq_right (none e he touch)
    exact ne (by simpa [odd] using zero)
  · by_contra! all
    have same : odd s (Cluster.restrict R W) x = odd s W x := by
      apply g.odd_eq hx ((restrict_null R null).trans null.symm)
      intro e he touch
      exact ite_eq_left (all e he touch)
    exact ne (same.trans (h x hx all))

end GMP.Cluster
