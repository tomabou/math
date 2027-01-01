import FastLDMI.Blocking.Issue
import FastLDMI.Blocking.Relay

/-! Transfer a maximal block back to the physical frozen problem.
A regular extension with one more shortest gain would give a regular
extension containing all the same local root records. -/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U] [Fintype U]
    {l : Ladder (V T I R) U} {p : Places U (V T I R)}
    {G : Records U K} {v : U → Word (V T I R) K} {claim : U → Finset I}
    {Q J : Finset U} {z : Option (V T I R → K)} {c : V T I R} {o : U}

variable {goal g : ℕ} {v' : Finset T}

def terminals (label : U → V T I R) (J : Finset U) := (J.image label).toLeft

structure Win (M : Mat (Axes T I) K) (d goal g : ℕ) (t : Finset T) (s : Finset I) : Prop where
  regular : Reg M (axes t s)
  terms : t.card = 2*g
  pairs : s.card = g*d
  limit : g ≤ goal
  blocked : g < goal → ∀ t' s', Reg M (axes t' s') → t ⊆ t' → s ⊆ s' →
    t'.card = 2*(g+1) → s'.card = (g+1)*d → False
  gains : 0 < goal → ∀ t' s', Reg M (axes t' s') → t'.card = 2 → s'.card = d → 0 < g

structure Sources (l : Ladder (V T I R) U) (p : Places U (V T I R)) : Prop where
  origin : Relabel l.sources (dais univ univ) p.label

namespace Sources
variable (r : Sources l p)
include r

omit [Field K] [Fintype U] [DecidableEq U] in
theorem target (sub : J ⊆ l.sources) : Target l p univ J (terminals p.label J) := by
  refine ⟨sub,?_⟩
  rw [root_dais]
  ext x
  cases x with
  | inl i => simp [terminals,root]
  | inr j =>
    have z : Sum.inr j ∉ J.image p.label := by
      intro h
      obtain ⟨i,u,v⟩ := mem_image.mp h
      have k := r.origin.mem (sub u)
      rw [root_dais,v] at k
      simp [root] at k
    simp [z,root]

omit [Field K] [Fintype U] [DecidableEq U] in
theorem lift (t : Finset T) : ∃ J, Target l p univ J t := by
  let A := t.image (root (I:=I) (R:=R))
  refine ⟨l.sources.filter (fun i => p.label i ∈ A),filter_subset ..,?_⟩
  rw [root_dais]
  apply Subset.antisymm
  · intro i q
    obtain ⟨j,u,rfl⟩ := mem_image.mp q
    exact (mem_filter.mp u).2
  intro i q
  have h : i ∈ dais (univ : Finset (V T I R)) univ := by
    rw [root_dais]
    obtain ⟨j,m,e⟩ := mem_image.mp q
    exact mem_image.mpr ⟨j,mem_univ _,e⟩
  obtain ⟨j,u,e⟩ := r.origin.onto i h
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨u,e.symm ▸ q⟩,e⟩

omit [Field K] [Fintype U] [DecidableEq U] in
theorem count (b : Target l p univ J t) : J.card = t.card := by
  rw [← card_image_of_injOn (f:=p.label) (s:=J)
    (fun i m j n e => r.origin.inj (b.sub m) (b.sub n) e),b.labels,root_dais]
  exact card_image_of_injective _ Sum.inl_injective

omit [Field K] [Fintype U] [DecidableEq U] in
theorem subset (b : Target l p univ J t) (c : Target l p univ Q v') (h : t ⊆ v') : J ⊆ Q := by
  intro i m
  have x := mem_image_of_mem p.label m
  rw [b.labels,root_dais] at x
  have y : p.label i ∈ Q.image p.label := by
    rw [c.labels,root_dais]
    obtain ⟨j,w,e⟩ := mem_image.mp x
    exact mem_image.mpr ⟨j,h w,e⟩
  obtain ⟨j,n,e⟩ := mem_image.mp y
  exact r.origin.inj (c.sub n) (b.sub m) e ▸ n

end Sources

theorem Station.win (r : Station M F d P univ u l p G v claim) (a : Sources l p)
    (h : Root.Grant G l.sources goal J Q g) :
    Earned P u l v claim Q ∧
    Win M d goal g (terminals p.label J) (harvest l claim Q) := by
  have b := a.target h.sources
  obtain ⟨e,k,z⟩ := r.root_accept b h.pairs h.sub h.regular
  have c := (a.count b).symm.trans h.count
  rw [c,mul_assoc] at k
  refine ⟨e,z,c,by omega,h.limit,?_,?_⟩
  · intro small t' s' reg u' inc x y
    obtain ⟨J',p'⟩ := a.lift t'
    have o : t'.card*d = 2*s'.card := by rw [x,y,mul_assoc]
    obtain ⟨W,l,w,i,q⟩ := r.root_extend p' h.pairs h.sub e inc o reg
    exact h.blocked small J' W (a.subset b p' u') p'.sub
      (by rw [a.count p',x,h.count]; omega) l w i q
  intro pos t' s' reg x y
  obtain ⟨J',p'⟩ := a.lift t'
  obtain ⟨W,w,i,q⟩ := r.root_first p' (show t'.card*d = 2*s'.card by rw [x,y]) reg
  exact h.gains pos J' W p'.sub ((a.count p').trans x) w i q

end
end FastLDMI.Blocking.Regions
