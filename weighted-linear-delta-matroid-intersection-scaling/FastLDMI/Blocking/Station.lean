import FastLDMI.Blocking.Local
import FastLDMI.Blocking.LadderCount

/-!
Assembly contract for the record gadget at a shell. A label at stage
k represents an honest nonempty selection of k+1 real pairs, whenever
its vector does not vanish. Dummy labels can therefore fill gaps.
The converse is phrased only in terms of nonzero linear tests.
-/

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

variable {U : Type} [DecidableEq U]
    {l : Ladder (V T I R) U} {p : Places U (V T I R)}
    {G : Records U K} {v : U → Word (V T I R) K} {claim : U → Finset I}
    {Q J : Finset U} {z : Option (V T I R → K)} {c : V T I R} {o : U}


structure Station (M : Mat (Axes T I) K) (F : Frozen T I R K) (d : ℕ)
    (P : Finset (Finset (V T I R))) (H : Finset (V T I R)) (u : Family T I R K)
    (l : Ladder (V T I R) U) (p : Places U (V T I R)) (G : Records U K)
    (v : U → Word (V T I R) K) (claim : U → Finset I) : Prop where
  focus : Focus M F d P H
  reference : Truth M F d P u
  wiring : l.Wiring G v
  names : l.Names p
  units : l.Values v p
  align : l.blocks = blocks F P H
  mate : p.mate = leftOf
  standalone : ∀ ⦃c⦄, c ∈ l.blocks → (l.inherited c = none ↔ leftOf c ∈ H)
  matrix : l.Physical G v (table F d P H)
  gaps : l.NoGaps
  earned : ∀ ⦃c k⦄, l.Stage c k → ∀ ⦃y⦄, l.Pick c k y → (∃ i, values v y i ≠ 0) →
    claim y ⊆ crew P c ∧ (claim y).card = k+1 ∧ Ray (values v y) (u (claim y) c)
  offers : 0 < d → ∀ ⦃c⦄, c ∈ l.blocks → ∀ s, 0 < weight P s c →
    ∀ q, test q (u s c) ≠ 0 → ∀ k, k+1 = weight P s c →
      k < l.depth c ∧ ∃ y, l.Pick c k y ∧ test q (values v y) ≠ 0

structure Target (l : Ladder (V T I R) U) (p : Places U (V T I R))
    (H : Finset (V T I R)) (J : Finset U) (t : Finset T) : Prop where
  sub : J ⊆ l.sources
  labels : J.image p.label = dais H t

namespace Station

variable (r : Station M F d P H u l p G v claim)
include r

theorem site (m : c ∈ l.blocks) : c ∈ blocks F P H := r.align ▸ m

theorem awake (m : c ∈ l.blocks) : Awake P c := (blocks_mem.mp (r.site m)).2.2.2

theorem crewSub (m : c ∈ l.blocks) : crew P c ⊆ realSet H :=
  r.focus.crew_sub (blocks_mem.mp (r.site m)).1

theorem source (b : Target l p H J t) (m : c ∈ l.blocks)
    (e : l.inherited c = some o) : o ∈ J := by
  have n : c ∈ dais H t := (r.focus.alone (r.site m)).mpr
    (fun q => by rw [(r.standalone m).mpr q] at e; contradiction)
  rw [← b.labels] at n
  obtain ⟨y,j,h⟩ := mem_image.mp n
  have eq := (r.names.sourceName (b.sub j) m).mp h
  exact Option.some.inj (eq.symm.trans e) ▸ j

theorem leaders (s : Finset I) : l.leads (weight P s) = burning F P H s := by
  ext c
  rw [Ladder.leads_mem,burning_mem,← r.align]
  by_cases m : c ∈ l.blocks
  · rw [r.standalone m]; tauto
  tauto

theorem area (b : Target l p H J t) (s : Finset I) :
    l.area p J (weight P s) = ground F P H t s := by
  ext x
  rw [Ladder.area,b.labels,r.leaders,r.mate,ground,arena]
  simp only [mem_union,mem_image,mem_biUnion,doublet_mem]
  constructor
  · rintro ((m|⟨c,k,rfl⟩)|m)
    · exact .inl m
    · exact .inr ⟨_,k,.inr rfl⟩
    obtain ⟨q,z⟩ := Ladder.lit_mem.mp m
    have h := r.site q
    by_cases a : leftOf x ∈ H
    · exact .inr ⟨x,burning_mem.mpr ⟨h,a,z⟩,.inl rfl⟩
    exact .inl ((r.focus.alone h).mpr a)
  rintro (m|⟨c,h,rfl|rfl⟩)
  · exact .inl (.inl m)
  · obtain ⟨q,_,a⟩ := burning_mem.mp h
    exact .inr (Ladder.lit_mem.mpr ⟨r.align.symm ▸ q,a⟩)
  exact .inl (.inr ⟨_,h,rfl⟩)

theorem basis (m : x ∈ ground F P H t s) (n : x ∉ l.lit (weight P s)) :
    Ray (u s x) (LDMI.basis x) := by
  obtain ⟨c,e,b⟩ := floor_mem.mp (r.focus.ground_sub m)
  by_cases a : Aux x
  · obtain ⟨j,rfl⟩ := a
    have k : tip j ∈ blocks F P H := blocks_tip.mpr ⟨b,mem_tip.mp c,e⟩
    rw [← r.align] at k
    exact r.reference.vacant e _ (Nat.eq_zero_of_not_pos
      (fun p => n (Ladder.lit_mem.mpr ⟨k,p⟩)))
  rw [r.reference.plain e a]

def normalize (l : Ladder (V T I R) U) (P : Finset (Finset (V T I R)))
    (u : Family T I R K) (s : Finset I) (x : V T I R) :=
  if x ∈ l.lit (weight P s) then u s x else LDMI.basis x

theorem signal (b : Target l p H J t)
    (w : Dressed (table F d P H) (u s) (ground F P H t s) z) :
    l.Signal p J (table F d P H) (weight P s) z (normalize l P u s) := by
  refine ⟨fun i m => if_neg m,?_⟩
  rw [r.area b]
  apply w.rays r.focus.alt
  intro i m
  by_cases k : i ∈ l.lit (weight P s)
  · rw [normalize,if_pos k]
  rw [normalize,if_neg k]
  exact r.basis m k

theorem supported (b : Target l p H J t)
    (w : Dressed (table F d P H) (u s) (ground F P H t s) z)
    (m : c ∈ l.blocks) (a : 0 < weight P s c) : ∃ q, test q (u s c) ≠ 0 := by
  have k : c ∈ ground F P H t s := by
    rw [← r.area b]
    exact mem_union_right _ (Ladder.lit_mem.mpr ⟨m,a⟩)
  obtain ⟨q,y,_⟩ := w.request r.focus.alt k
  exact ⟨q,y⟩

theorem allow (b : Target l p H J t) (ok : d = 0 → s = ∅)
    (w : Dressed (table F d P H) (u s) (ground F P H t s) z) :
    l.Allow J (weight P s) := by
  refine ⟨?_,fun _ m _ _ e => r.source b m e⟩
  intro c m
  by_cases a : 0 < weight P s c
  · have q : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [ok e,weight] at a)
    obtain ⟨y,n⟩ := r.supported b w m a
    have le := (r.offers q m _ a _ n (weight P s c - 1) (by omega)).1
    omega
  omega

theorem available (ok : d = 0 → s = ∅) (m : c ∈ l.blocks) (a : 0 < weight P s c) :
    l.Available v (weight P s) c (normalize l P u s c) := by
  have q : 0 < d := Nat.pos_of_ne_zero (fun e => by simp [ok e,weight] at a)
  rw [normalize,if_pos (Ladder.lit_mem.mpr ⟨m,a⟩)]
  exact fun _ n _ e => (r.offers q m _ a _ n _ e).2

theorem mass (p' : Paired G.m Q) (sub : Q ⊆ G.E) (k : l.Closed Q)
    (eq : ∀ c ∈ l.blocks, l.span Q c = weight P s c) :
    Q.card = 4*(s ∩ realSet H).card := by
  have e := sum_congr rfl eq
  rw [r.wiring.count p' sub k.selected,e,r.align,r.focus.count]

variable [Fintype U]

theorem first (b : Target l p H J t) (ok : d = 0 → s = ∅)
    (w : Dressed (table F d P H) (u s) (ground F P H t s) z) :
    ∃ Q, Paired G.m Q ∧ Q ⊆ G.E ∧ Q.card = 4*(s ∩ realSet H).card ∧
      Observes G.A (values v) (J ∪ Q) z := by
  obtain ⟨Q,a,e,k,m,h⟩ := r.wiring.start r.names r.units b.sub r.focus.alt
    r.matrix r.gaps (r.allow b ok w) (r.signal b w) (fun _ j g => r.available ok j g)
  exact ⟨Q,a,e,r.mass a e k.toClosed m,h⟩

end Station

end
end FastLDMI.Blocking.Regions
