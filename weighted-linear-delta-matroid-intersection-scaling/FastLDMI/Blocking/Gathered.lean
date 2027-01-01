import FastLDMI.Blocking.Station

/-!
Only final exits contribute to the selected original real pairs. For
an accepted record support, every such exit is nonzero. The equality
of the sampled directions then holds for every linear test.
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


def ends (l : Ladder (V T I R) U) (Q : Finset U) : Finset U := by
  classical exact Q.filter fun y => ∃ c, l.Last Q c y

def harvest (l : Ladder (V T I R) U) (claim : U → Finset I) (Q : Finset U) :=
  (ends l Q).biUnion claim

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem ends_mem {y : U} : y ∈ ends l Q ↔ ∃ c, l.Last Q c y := by
  classical
  simp only [ends,mem_filter]
  exact and_iff_right_of_imp (by rintro ⟨c,m⟩; exact m.mem)

omit [DecidableEq T] [DecidableEq R] in
theorem harvest_mem : b ∈ harvest l claim Q ↔ ∃ c y, l.Last Q c y ∧ b ∈ claim y := by
  simp only [harvest,mem_biUnion,ends_mem]
  grind

structure Earned (P : Finset (Finset (V T I R))) (u : Family T I R K)
    (l : Ladder (V T I R) U) (v : U → Word (V T I R) K)
    (claim : U → Finset I) (Q : Finset U) : Prop extends l.Closed Q where
  lastOK : ∀ ⦃c y⦄, l.Last Q c y →
    claim y ⊆ crew P c ∧ (claim y).card = l.span Q c ∧ Ray (values v y) (u (claim y) c)

namespace Station
variable (r : Station M F d P H u l p G v claim)
include r

theorem harvest_sub (e : Earned P u l v claim Q) : harvest l claim Q ⊆ realSet H := by
  intro i hi
  obtain ⟨c,y,m,k⟩ := harvest_mem.mp hi
  exact r.crewSub m.block.1 ((e.lastOK m).1 k)

theorem harvest_piece (e : Earned P u l v claim Q) {y : U} (m : l.Last Q c y) :
    harvest l claim Q ∩ crew P c = claim y := by
  ext i
  simp only [mem_inter,harvest_mem]
  constructor
  · rintro ⟨⟨n,j,g,k⟩,h⟩
    have a := crew_mem.mp ((e.lastOK g).1 k)
    have eq := r.reference.unique (r.awake g.block.1) (r.awake m.block.1) a (crew_mem.mp h)
    subst n
    rw [← g.unique e.toClosed m]
    exact k
  exact fun t => ⟨⟨_,_,m,t⟩,(e.lastOK m).1 t⟩

theorem harvest_size (e : Earned P u l v claim Q) (m : c ∈ l.blocks) :
    l.span Q c = weight P (harvest l claim Q) c := by
  by_cases b : 0 < l.span Q c
  · obtain ⟨y,h⟩ := e.last r.wiring m b
    rw [weight,r.harvest_piece e h,(e.lastOK h).2.1]
  rw [Nat.eq_zero_of_not_pos b,eq_comm,weight_zero]
  ext i
  simp only [mem_inter,harvest_mem,notMem_empty,iff_false]
  rintro ⟨⟨n,j,g,k⟩,h⟩
  have a := crew_mem.mp ((e.lastOK g).1 k)
  have eq := r.reference.unique (r.awake g.block.1) (r.awake m) a (crew_mem.mp h)
  subst n
  exact b g.block.2

theorem harvest_count (e : Earned P u l v claim Q) (a : Paired G.m Q) (b : Q ⊆ G.E) :
    Q.card = 4*(harvest l claim Q).card := by
  have z := r.mass a b e.toClosed (fun _ m => r.harvest_size e m)
  rw [inter_eq_left.mpr (r.harvest_sub e)] at z
  exact z

theorem harvest_match (e : Earned P u l v claim Q) : l.Matches Q v (u (harvest l claim Q)) := by
  intro c y m
  have sub := (e.lastOK m).1
  rw [r.reference.depends (r.awake m.block.1) _ (claim y)
    ((r.harvest_piece e m).trans (inter_eq_left.mpr sub).symm)]
  exact (e.lastOK m).2.2

theorem fixed (e : Earned P u l v claim Q) :
    l.Fixed (l.span Q) (normalize l P u (harvest l claim Q)) ∧
    l.Matches Q v (normalize l P u (harvest l claim Q)) := by
  have a := (Ladder.fixed_eq l p ∅ (fun _ m => r.harvest_size e m)).1
  refine ⟨fun i h => ?_,fun c y m => ?_⟩
  · rw [normalize,← a,if_neg h]
  rw [normalize,← a,if_pos (Ladder.lit_mem.mpr m.block)]
  exact r.harvest_match e m

variable [Fintype U]

theorem earned_all (b : Target l p H J t) (a : Paired G.m Q) (sub : Q ⊆ G.E)
    (h : Observes G.A (values v) (J ∪ Q) z) :
    l.Active J Q ∧ Earned P u l v claim Q := by
  obtain ⟨k,m,e,j⟩ := r.wiring.read r.names r.units b.sub a sub r.focus.alt r.matrix h
  refine ⟨k,k.toClosed,?_⟩
  intro c y f
  obtain ⟨i,n⟩ := e.nonzero r.focus.alt (Ladder.lit_mem.mpr f.block)
  have w := ((j f).ne i).mpr n
  obtain ⟨t,k,g⟩ := f
  obtain ⟨a,d,u⟩ := r.earned k.stage ⟨k.pos,k.eq⟩ ⟨i,w⟩
  exact ⟨a,d.trans g,u⟩

theorem read (b : Target l p H J t) (a : Paired G.m Q) (sub : Q ⊆ G.E)
    (q : l.Active J Q) (e : Earned P u l v claim Q) :
    Observes G.A (values v) (J ∪ Q) z ↔
      Dressed (table F d P H) (u (harvest l claim Q))
        (ground F P H t (harvest l claim Q)) z := by
  obtain ⟨k,m⟩ := r.fixed e
  rw [q.iff_dressed r.wiring r.names r.units b.sub a sub r.focus.alt r.matrix k m,
    (Ladder.fixed_eq l p J (fun _ m => r.harvest_size e m)).2,r.area b]
  apply dressed_rays r.focus.alt
  intro i h
  by_cases z : i ∈ l.lit (weight P (harvest l claim Q))
  · rw [normalize,if_pos z]
  rw [normalize,if_neg z]
  exact (r.basis h z).symm

omit r in
theorem root_accept (r : Station M F d P univ u l p G v claim)
    (b : Target l p univ J t) (a : Paired G.m Q) (sub : Q ⊆ G.E)
    (h : Reg G.A (J ∪ Q)) :
    Earned P u l v claim Q ∧ t.card*d = 2*(harvest l claim Q).card ∧
      Reg M (axes t (harvest l claim Q)) := by
  obtain ⟨q,e⟩ := r.earned_all (z := none) b a sub h
  exact ⟨e,(r.reference.local_root r.focus).mp ((r.read (z := none) b a sub q e).mp h)⟩

theorem shell_accept (b : Target l p H {o} ∅) (a : Paired G.m Q) (sub : Q ⊆ G.E)
    (nz : ∃ i, G.emit (values v) o Q i ≠ 0) :
    Earned P u l v claim Q ∧
      Ray (G.emit (values v) o Q) (answer F d P u H (harvest l claim Q)) := by
  obtain ⟨i,m⟩ := nz
  have d (z : V T I R → K) :
      Observes G.A (values v) ({o} ∪ Q) (some z) ↔ test z (G.emit (values v) o Q) ≠ 0 := by
    rw [observes_test G.alt,singleton_union]; rfl
  obtain ⟨q,e⟩ := r.earned_all b a sub ((d (LDMI.basis i)).mpr (by rw [test_basis]; exact m))
  refine ⟨e,ray_of_tests (fun z => ?_)⟩
  rw [← d,r.read b a sub q e,r.reference.local_shell r.focus]

end Station

end
end FastLDMI.Blocking.Regions
