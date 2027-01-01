import LDMI.Separate

/-! Removal of forced pieces. When D is sealed in D ∪ R, all admissible
partner maps pair D internally in the same way, leaving the original holes
on R. This lemma also applies with a nonempty set of allowed holes. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Field K] [Field W] [LinearOrder W]
  [IsStrictOrderedRing W] {d : Dual V W} {A : Mat V K}
  {J P Q R S T L U D H : Finset V} {i x y k : V} {m n : V → V}
set_option linter.unusedSectionVars false

theorem Legal.part (a : Legal d A J (P ∪ Q) m) (ap : Apart d J P Q) : Legal d A J P m := by
  refine ⟨a.partialM.restrict subset_union_left,?_⟩
  intro k hk hp
  rcases ap.cuts _ hk with s|s
  · rw [disjoint_iff_inter_eq_empty.mp s]; simp [ports]
  rw [show P ∩ d.inside k = (P ∪ Q) ∩ d.inside k by grind]
  exact a.cap k hk hp

theorem Legal.other (a : Legal d A J (P ∪ Q) m) (ap : Apart d J P Q) : Legal d A J Q m := by
  rw [union_comm] at a; exact a.part ap.symm

structure Accept (d : Dual V W) (A : Mat V K) (J P L : Finset V) (m : V → V) : Prop
    extends Legal d A J P m where
  holes : ports P m ⊆ L

namespace Accept

theorem empty (a : Accept d A J P ∅ m) : Match (d.Tight A) P m :=
  a.partialM.closed (subset_empty.mp a.holes)

theorem escapes (a : Accept d A J U L m) (p : P ⊆ U)
    (h : i ∈ ports P m) (n : i ∉ L) :
    m i ∈ U ∧ m i ∉ P ∧ m (m i) = i ∧ d.Tight A i (m i) := by
  obtain ⟨he,hm⟩ := mem_ports.mp h
  obtain ⟨u,v,w,e,_⟩ := a.partialM.nonport (p he) (fun g => n (a.holes g))
  exact ⟨u,hm.resolve_left v,w,e⟩

theorem odd (a : Accept d A J P L m) (h : P.card % 2 = 1) : (ports P m).Nonempty := by
  have p := a.partialM.parity
  by_contra g
  rw [not_nonempty_iff_eq_empty.mp g,card_empty,h] at p
  contradiction

end Accept

theorem Firm.force (a : Firm d A J P x S) (h : Accept d A J P S m) : ports P m = {x} :=
  (a.choose_spec.force m h.toLegal h.holes).1

theorem Firm.unique (a : Firm d A J P x S) (h : Accept d A J P S m) (g : Accept d A J P S n)
    (hi : i ∈ P.erase x) : m i = n i :=
  ((a.choose_spec.force m h.toLegal h.holes).2 i hi).trans
    ((a.choose_spec.force n g.toLegal g.holes).2 i hi).symm

theorem Firm.of_loose (a : Loose d A J P x) (hx : x ∈ S)
    (force : ∀ m, Accept d A J P S m → ports P m = {x})
    (agree : ∀ m, Accept d A J P S m → ∀ n, Accept d A J P S n → ∀ i ∈ P.erase x, m i = n i) :
    Firm d A J P x S := by
  obtain ⟨m,h⟩ := a
  have am : Accept d A J P S m := ⟨h.legal,h.ports_eq.subset.trans (singleton_subset_iff.mpr hx)⟩
  refine ⟨m,h,fun n g hn => ?_⟩
  have an : Accept d A J P S n := ⟨g,hn⟩
  exact ⟨force n an,agree n an m am⟩

structure Certain (d : Dual V W) (A : Mat V K) (J P : Finset V) : Prop where
  solid : Solid d A J P
  agree : ∀ m, Accept d A J P ∅ m → ∀ n, Accept d A J P ∅ n → ∀ i ∈ P, m i = n i

structure Seal (d : Dual V W) (A : Mat V K) (J D R L : Finset V) : Prop where
  apart : Apart d J D R
  solid : Solid d A J D
  closed : ∀ m, Accept d A J (D ∪ R) L m → Paired m D
  agree : ∀ m, Accept d A J (D ∪ R) L m → ∀ n, Accept d A J (D ∪ R) L n → ∀ i ∈ D, m i = n i

namespace Seal
variable (a : Seal d A J D R L)
include a

theorem ports_eq (h : Accept d A J (D ∪ R) L m) : ports R m = ports (D ∪ R) m := by
  have v := h.partialM.minus subset_union_left (a.closed m h)
  have := a.apart.disj
  rwa [show (D ∪ R) \ D = R by grind] at v

theorem rest (h : Accept d A J (D ∪ R) L m) : Accept d A J R L m :=
  ⟨h.toLegal.other a.apart,(a.ports_eq h).subset.trans h.holes⟩

theorem firm (g : Firm d A J R x L) (e : x ∈ L) : Firm d A J (D ∪ R) x L := by
  refine Firm.of_loose (a.solid.loose g.loose a.apart) e ?_ ?_
  · intro m hm; rw [← a.ports_eq hm]; exact g.force (a.rest hm)
  intro m hm m' hm' i hi
  rcases mem_erase.mp hi with ⟨ne,hi⟩
  rcases mem_union.mp hi with hi|hi
  · exact a.agree _ hm _ hm' _ hi
  exact g.unique (a.rest hm) (a.rest hm') (mem_erase.mpr ⟨ne,hi⟩)

omit a in
theorem certain (a : Seal d A J D R ∅) (g : Certain d A J R) : Certain d A J (D ∪ R) := by
  refine ⟨a.solid.union g.solid a.apart,?_⟩
  intro m hm n hn i hi
  rcases mem_union.mp hi with hi|hi
  · exact a.agree _ hm _ hn _ hi
  exact g.agree _ (a.rest hm) _ (a.rest hn) _ hi

end Seal

theorem Certain.empty (d : Dual V W) (A : Mat V K) (J : Finset V) : Certain d A J ∅ :=
  ⟨Solid.empty ..,by simp⟩

theorem Certain.rigid (h : Certain d A d.cuts P) (v : d.Valid A L) (sub : P ⊆ L) :
    ∃ m, Rigid (Edge A) P m ∧ Sharp d d.cuts P m ∧ d.TM A P m := by
  obtain ⟨m,hm,ha⟩ := h.solid
  have tm : d.TM A P m := ⟨hm,fun k hk _ => ha.thin k hk⟩
  refine ⟨m,tm.rigid v sub ?_,ha,tm⟩
  intro n hn
  exact h.agree n ⟨hn.legal,(no_ports hn.1.toPaired).subset⟩ m
    ⟨tm.legal,(no_ports hm.toPaired).subset⟩

/-- A pair of open pieces is forced by showing that the first piece's
ports are allowed, its forced port enters the second piece, and the latter's
ports then lie in its own allowed set. -/
theorem Seal.pair (a : Alt A) (p : Firm d A J P x S) (q : Firm d A J Q y T)
    (d0 : Apart d J P Q) (ap : Apart d J (P ∪ Q) R) (e : d.Tight A x y)
    (left : ∀ m, Accept d A J (P ∪ Q ∪ R) L m → ports P m ⊆ S)
    (right : ∀ m, Accept d A J (P ∪ Q ∪ R) L m → x ∈ ports P m →
      m x ∈ Q ∧ ports Q m ⊆ T) :
    Seal d A J (P ∪ Q) R L := by
  have xp := p.mem
  have yq := q.mem
  have xq := d0.inl xp
  have yp := d0.inr yq
  have u : ∀ m, Accept d A J (P ∪ Q ∪ R) L m →
      Accept d A J P S m ∧ Accept d A J Q T m ∧ m x = y ∧ m y = x := by
    intro m h
    have lp : Accept d A J P S m := ⟨(h.toLegal.part ap).part d0,left m h⟩
    obtain ⟨r,l⟩ := right m h (by rw [p.force lp]; exact mem_singleton_self _)
    have lq : Accept d A J Q T m := ⟨(h.toLegal.part ap).other d0,l⟩
    have i := h.partialM.inv x (by grind) (by grind) (by grind)
    have hm : m x ∈ ports Q m := by grind
    have j : m x = y := mem_singleton.mp ((q.force lq).subset hm)
    exact ⟨lp,lq,j,by rwa [← j]⟩
  refine ⟨ap,p.loose.link a q.loose d0 e,?_,?_⟩
  · intro m h
    obtain ⟨lp,lq,xy,yx⟩ := u m h
    have r := lp.partialM.single (p.force lp)
    have z := lq.partialM.single (q.force lq)
    have w := paired_two (a.ne e.1) xy yx
    rw [show P ∪ Q = P.erase x ∪ Q.erase y ∪ {x,y} by grind]
    exact (r.toPaired.union z.toPaired).union w
  · intro m h n g i hi
    obtain ⟨lp,lq,xy,yx⟩ := u m h
    obtain ⟨np,nq,xy',yx'⟩ := u n g
    rcases mem_union.mp hi with hi|hi
    · by_cases ex : i = x
      · subst i; exact xy.trans xy'.symm
      exact p.unique lp np (mem_erase.mpr ⟨ex,hi⟩)
    · by_cases ey : i = y
      · subst i; exact yx.trans yx'.symm
      exact q.unique lq nq (mem_erase.mpr ⟨ey,hi⟩)

theorem Accept.singleton_rest (h : Accept d A J (P ∪ Q) S m) (ap : Apart d J P Q)
    (hx : x ∈ P) (e : ports (P ∪ Q) m = {x}) (p : ports P m = {x}) :
    Accept d A J Q ∅ m := by
  have n := ap.inl hx
  refine ⟨h.toLegal.other ap,?_⟩
  intro i hi
  have ip := ports_subset hi
  have he : i ∉ ports (P ∪ Q) m := by rw [e]; grind
  obtain ⟨u,v,w,_,_⟩ := h.partialM.nonport (mem_union_right P ip) he
  have im : m i ∈ P := by grind
  have g : m i ∈ ports P m := mem_ports.mpr ⟨im,.inr (by rw [w]; exact ap.inr ip)⟩
  have z : m i = x := mem_singleton.mp (p.subset g)
  have ho : m i ∈ ports (P ∪ Q) m := by rw [e]; simp [z]
  grind

theorem Firm.terminal (g : Firm d A J P x T) (c : Certain d A J Q)
    (ap : Apart d J P Q) (hx : x ∈ S) (xt : x ∈ T)
    (f : ∀ m, Accept d A J (P ∪ Q) S m → ports (P ∪ Q) m = {x} ∧ ports P m = {x}) :
    Firm d A J (P ∪ Q) x S := by
  have u := c.solid.loose g.loose ap.symm
  rw [union_comm] at u
  refine Firm.of_loose u hx (fun m h => (f m h).1) ?_
  intro m h n v i hi
  obtain ⟨a,b⟩ := f m h
  obtain ⟨a',b'⟩ := f n v
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  rcases mem_union.mp hi with hi|hi
  · exact g.unique (m := m) (n := n)
      ⟨h.toLegal.part ap,b.subset.trans (singleton_subset_iff.mpr xt)⟩
      ⟨v.toLegal.part ap,b'.subset.trans (singleton_subset_iff.mpr xt)⟩ (mem_erase.mpr ⟨ne,hi⟩)
  exact c.agree _ (h.singleton_rest ap g.mem a b) _ (v.singleton_rest ap g.mem a' b') i hi

end LDMI
