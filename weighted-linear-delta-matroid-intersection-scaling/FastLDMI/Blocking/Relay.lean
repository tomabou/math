import FastLDMI.Blocking.Gathered

/-!
A physical extension retaining every old real pair lifts to a record
extension retaining every old record. Child choices need be retained
only when their local count is unchanged. In a proper shell, each
shelf detects all tests on all physical choices of its prescribed size.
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

variable {U : Type} [DecidableEq U] [Fintype U]
    {l : Ladder (V T I R) U} {p : Places U (V T I R)}
    {G : Records U K} {v : U → Word (V T I R) K} {claim : U → Finset I}
    {Q J : Finset U} {z : Option (V T I R → K)} {c : V T I R} {o : U}


namespace Station

variable (r : Station M F d P H u l p G v claim)
include r

theorem extend (b : Target l p H J t) (ok : d = 0 → s = ∅)
    (a : Paired G.m Q) (sub : Q ⊆ G.E) (e : Earned P u l v claim Q)
    (inc : harvest l claim Q ⊆ s) (w : Dressed (table F d P H) (u s) (ground F P H t s) z) :
    ∃ W, Q ⊆ W ∧ Paired G.m W ∧ W ⊆ G.E ∧ W.card = 4*(s ∩ realSet H).card ∧
      Observes G.A (values v) (J ∪ W) z := by
  have mono (c : V T I R) (m : c ∈ l.blocks) : l.span Q c ≤ weight P s c := by
    rw [r.harvest_size e m,weight,weight]
    exact card_le_card (inter_subset_inter inc Subset.rfl)
  have same (c : V T I R) (m : c ∈ l.blocks) (k : l.span Q c = weight P s c) (y : U)
      (h : l.Last Q c y) : Ray (values v y) (normalize l P u s c) := by
    have j : 0 < weight P s c := k ▸ h.block.2
    rw [normalize,if_pos (Ladder.lit_mem.mpr ⟨m,j⟩)]
    have eq : harvest l claim Q ∩ crew P c = s ∩ crew P c :=
      eq_of_subset_of_card_le (inter_subset_inter inc Subset.rfl)
        (k.ge.trans_eq (r.harvest_size e m))
    rw [← r.reference.depends (r.awake m) _ _ eq]
    exact r.harvest_match e h
  obtain ⟨W,h,q,g,f,k,z⟩ := r.wiring.route r.names r.units b.sub r.focus.alt r.matrix
    r.gaps a sub e.toClosed (r.allow b ok w) (r.signal b w) mono same
    (fun _ m t => r.available ok m (Nat.zero_le _ |>.trans_lt t))
  exact ⟨W,h,q,g,r.mass q g f.toClosed k,z⟩

omit r in
theorem root_extend (r : Station M F d P univ u l p G v claim)
    (b : Target l p univ J t) (a : Paired G.m Q) (sub : Q ⊆ G.E)
    (e : Earned P u l v claim Q) (inc : harvest l claim Q ⊆ s)
    (short : t.card*d = 2*s.card) (reg : Reg M (axes t s)) :
    ∃ W, Q ⊆ W ∧ Paired G.m W ∧ W ⊆ G.E ∧ Reg G.A (J ∪ W) := by
  have ok : d = 0 → s = ∅ := by
    intro k; rw [k,mul_zero] at short
    exact card_eq_zero.mp (by omega)
  obtain ⟨W,m,q,z,_,h⟩ := r.extend b ok a sub e inc
    ((r.reference.local_root r.focus).mpr ⟨short,reg⟩)
  exact ⟨_,m,q,z,h⟩

omit r in
theorem root_first (r : Station M F d P univ u l p G v claim)
    (b : Target l p univ J t) (short : t.card*d = 2*s.card) (reg : Reg M (axes t s)) :
    ∃ W, Paired G.m W ∧ W ⊆ G.E ∧ Reg G.A (J ∪ W) := by
  have ok : d = 0 → s = ∅ := by
    intro k; rw [k,mul_zero] at short
    exact card_eq_zero.mp (by omega)
  obtain ⟨W,q,z,_,h⟩ := r.first b ok ((r.reference.local_root r.focus).mpr ⟨short,reg⟩)
  exact ⟨_,q,z,h⟩

variable {h : ℕ} {y : ℤ} {L : List (Entry U (V T I R) K)}

theorem detect (b : Target l p H {o} ∅) (a : Plane G o h) (pos : 0 < d)
    (k : y = G.g o + 2*(s ∩ realSet H).card) {z : V T I R → K}
    (testOK : test z (answer F d P u H s) ≠ 0) :
    Detect G o v y z := by
  obtain ⟨Q,g,l,t,j⟩ := r.first b (fun e => (pos.ne' e).elim)
    ((r.reference.local_shell r.focus z).mpr testOK)
  rw [singleton_union] at j
  exact ⟨Q,⟨l,g,fun _ m => a.top (l m)⟩,by omega,(observes_test G.alt z).mp j⟩

theorem selected (b : Target l p H {o} ∅) (a : Plane G o h) (pos : 0 < d)
    (shelf : Output G o v y L) (k : y = G.g o + 2*(s ∩ realSet H).card) {z : V T I R → K}
    (testOK : test z (answer F d P u H s) ≠ 0) :
    ∃ i ∈ L, test z (Word.vector i) ≠ 0 := by
  by_contra! e
  exact shelf.detects _ (r.detect b a pos k testOK) e

theorem exactOutput (b : Target l p H {o} ∅)
    (shelf : Output G o v y L) {e : Entry U (V T I R) K} (m : e ∈ L) :
    let Q := records G.m e.2
    let s := harvest l claim Q
    Earned P u l v claim Q ∧ s ⊆ realSet H ∧ y = G.g o + 2*s.card ∧
      Ray (Word.vector e) (answer F d P u H s) := by
  have a := shelf.realized _ m
  obtain ⟨i,n⟩ := shelf.used _ m
  obtain ⟨k,f⟩ := r.shell_accept b a.group.pairs a.group.sub ⟨i,(a.direction.ne _).mpr n⟩
  have count := r.harvest_count k a.group.pairs a.group.sub
  have := a.count
  exact ⟨k,r.harvest_sub k,by omega,a.direction.symm.trans f⟩

end Station

end
end FastLDMI.Blocking.Regions
