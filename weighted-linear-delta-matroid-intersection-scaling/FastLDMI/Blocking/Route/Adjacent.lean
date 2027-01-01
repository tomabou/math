import FastLDMI.Blocking.Route.Linked

/-! Order and separation properties of the installed sites. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms Arms.Dag Arms.TF Polar
open scoped symmDiff Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B C : Matrix V V K} {f g x y z : V → K}
  {s t u q D F U N : Finset V} {p r a b j l : V}
  {E E' : List (Arms.Slot V K)}
variable {I : Type} [Fintype I] [LinearOrder I]
  {A : I → I → K} {S L P Q R W : Finset I}
  {v : I → V → K} {d : I → Finset V} {tgt left right : I → K}
  {i k m n c e : I} {X Y : Band I V K} {G H J : List (Band I V K)}
variable {src : I → V}
variable {own : I → Band I V K} {Z : I → I → K}


def Ahead (B : Matrix V V K) (X Y : Band I V K) :=
  TF.Before X Y ∧ Cross B X.site.zone Y.site.zone X.site.normal (B X.site.pivot)

omit [Fintype I] in
theorem grouped (q : March h B s (sites G) t) (a : Aligned G)
    (m : X ∈ G) (n : Y ∈ G) (b : X ≠ Y) :
    Ahead B X Y ∨ Ahead B Y X := by
  induction G generalizing s with
  | nil => simp at m
  | cons Z G ih =>
    obtain ⟨t,_,_,z,r⟩ := q.step
    rcases List.mem_cons.mp m with rfl|l <;> rcases List.mem_cons.mp n with rfl|w
    · exact (b rfl).elim
    · exact Or.inl ⟨a.cons.1 _ w,z.restrict Subset.rfl
        (r.member (List.mem_map_of_mem w)).2.1⟩
    · exact Or.inr ⟨a.cons.1 _ l,z.restrict Subset.rfl
        (r.member (List.mem_map_of_mem l)).2.1⟩
    exact ih r a.cons.2 l w

omit [Fintype I] [LinearOrder I] in
theorem closure (q : March h B s (sites G) t) (m : X ∈ G) :
    Cross B X.site.zone t X.site.normal (B X.site.pivot) := by
  induction G generalizing s with
  | nil => simp at m
  | cons Z G ih =>
    obtain ⟨u,_,_,z,r⟩ := q.step
    rcases List.mem_cons.mp m with rfl|m
    · exact z.restrict Subset.rfl r.sub
    exact ih r m

omit [Fintype I] [LinearOrder I] in
theorem parts (q : March h B s (sites G) t) (n : l ∈ s) :
    l ∈ t ∨ ∃ X ∈ G, l ∈ X.site.zone := by
  induction G generalizing s with
  | nil => exact Or.inl (q.last ▸ n)
  | cons X G ih =>
    obtain ⟨u,_,rfl,z,r⟩ := q.step
    rcases mem_union.mp n with n|n
    · exact Or.inr ⟨X,.head _,n⟩
    rcases ih r n with k|⟨Y,m,v⟩
    · exact Or.inl k
    exact Or.inr ⟨Y,.tail _ m,v⟩

omit [Fintype I] [LinearOrder I] [DecidableEq V] [Fintype V] in
theorem retreat (c : Cross B X.site.zone t X.site.normal (B X.site.pivot))
    (a : Alt B) (w : l ∈ t) : X.site.off (B l) := by
  intro i m
  rw [a.skew l i,c.entries _ m _ w,a.skew l X.site.pivot,neg_mul,mul_comm]

namespace Layout
variable (z₀ : Layout h B s p r G v d)
include z₀
omit [Fintype I]

theorem member (m : X ∈ G) :
    X.site.Active h B ∧ X.site.zone ⊆ s ∧ Disjoint X.site.zone ({p,r} : Finset V) :=
  z₀.chain.member (List.mem_map_of_mem m)

theorem apart (m : X ∈ G) (n : Y ∈ G) (d : X ≠ Y) : Disjoint X.site.zone Y.site.zone := by
  rcases grouped z₀.chain z₀.align m n d with c|c
  · exact c.2.disjoint
  exact c.2.disjoint.symm

theorem orth (m : X ∈ G) (n : Y ∈ G) (d : X ≠ Y) : X.site.orth Y.site B := by
  intro x o
  rcases grouped z₀.chain z₀.align m n d with c|c
  · apply (z₀.member n).1.aligned
    exact ⟨0,fun i y => by rw [zero_mul];exact (retreat c.2 z₀.clean.alt y).silent o⟩
  exact (z₀.member n).1.aligned
    ⟨_,fun i y => (c.2.across o.1 y).trans (mul_comm ..)⟩

end Layout
end
end FastLDMI.Blocking.Route
