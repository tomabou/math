import GMP.Near.Bins.Meaning

/-!
# Linking the ordinary lists to union search

Eligibility of a row is its numerical bit together with continued
activity. Membership in the local list is part of that bit through
the existence of the corresponding registration. Hence restricting
to actual registrations of the vertex leaves it unchanged.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Backend (E : Type) := Prefix.Ordinary (Store E)

structure Network where
  g : Graph
  height : ℕ
  rank : ℕ → ℕ
  ok : Union.Shape g height rank

structure Labels (s : File) (g : Graph) : Prop where
  count : owners s = Near.count g+1
  registered : ∀ i < entries s, member g (owner s i) (row s i)

variable {E : Type} {x : Epoch}

def scene (N : Network) (R : Rule x) (S : Snapshot E) (d : Prefix.Directory)
    (r : Prefix.Links) (f : Prefix.Directory) (A B : ℕ) : Union.World (Backend E) where
  g := N.g
  copies := R.copies
  references := S.references
  h := N.height
  rank := N.rank
  shape := N.ok
  live l u i := R.Chosen l u i ∧ S.active i
  color := S.color
  key := S.key
  valid := (population S x d r f A B).valid
  bank := (population S x d r f A B).bank

def embedded (e : Backend E) := e.1.2.1.1.1

def locateAt (v : Backend E × Union.Call) := address (embedded v.1) v.2.1 v.2.2.1

def locateFormula (E : Type) : Formula Bit (locateAt (E := E)) := by
  unfold locateAt address join heads file owners embedded
  fixed_formula

def locator (E : Type) : Prefix.Locator (Backend E) :=
  ⟨(locateFormula E).run,(locateFormula E).check⟩

def service (a : Access E) := Prefix.service (names a) (reader a) (locator E)

variable {N : Network} {S : Snapshot E} {d f : Prefix.Directory}
    {r : Prefix.Links} {R : Rule x} {l i u A B : ℕ}

theorem Labels.has (h : Labels (file x.1) N.g) (a : R.Chosen l u i) : member N.g u i := by
  obtain ⟨j,hj,rfl,rfl,_⟩ := a
  exact h.registered j hj

theorem Labels.in_range (h : Labels (file x.1) N.g)
    (hu : Cluster.Valid (Near.count N.g) u) : u < heads x := by
  rw [heads,h.count]
  exact Nat.lt_succ_of_le hu.2

theorem Compiled.fit (h : Compiled R d r f) (label : Labels (file x.1) N.g)
    (S : Snapshot E) (A B : ℕ) :
    Prefix.Fits (population S x d r f A B) (scene N R S d r f A B) (locator E) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro e he c hc
  have same : embedded e = x := he.1.2.1.1
  have hu := label.in_range hc.2.1
  have hl : c.1 < R.copies := hc.1
  simp only [locator,(locateFormula E).value,locateAt,same]
  refine ⟨(join_lt hl hu).trans_eq h.outer.size.symm,?_⟩
  funext i
  apply propext
  rw [h.member S A B hl hu i]
  exact ⟨fun m => ⟨label.has m.1,m⟩,And.right⟩

theorem service_spec (a : Access E) : ∃ A B C, ∀ (N : Network) (x : Epoch)
    (R : Rule x) (S : Snapshot E) d r f,
    Honors x S a → Labels (file x.1) N.g → Compiled R d r f →
    Union.Laws (service a) (scene N R S d r f A B) C := by
  obtain ⟨A,B,C,h⟩ := Prefix.service_bound (names a) (reader a) (locator E)
  refine ⟨A,B,C,?_⟩
  intro N x R S d r f access label made
  exact h (pool x S) d r f (scene N R S d r f A B) (access.singles made.ok)
    (access.names made.ok) (made.points S A) (made.fit label S A B)

end GMP.Near.Bins
