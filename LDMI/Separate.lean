import LDMI.Awake

/-! Cutting and joining supports. Two pieces may be considered independently
when they are disjoint and no constrained cut meets both. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] {d : Dual V W} {A : Mat V K}
  {J P Q R S T L U : Finset V} {i x y k : V} {m n : V → V}
set_option linter.unusedSectionVars false

structure Apart (d : Dual V W) (J P Q : Finset V) : Prop where
  disj : Disjoint P Q
  cuts : ∀ h ∈ J, Disjoint P (d.inside h) ∨ Disjoint Q (d.inside h)

/-- A region contains every cut it meets. -/
def Region (d : Dual V W) (J P : Finset V) :=
  ∀ h ∈ J, d.inside h ⊆ P ∨ Disjoint P (d.inside h)

theorem Region.apart (a : Region d J P) (q : Disjoint P Q) : Apart d J P Q := by
  refine ⟨q,fun h hh => ?_⟩
  rcases a h hh with s|e
  · exact Or.inr (q.symm.mono_right s)
  exact Or.inl e

namespace Apart

variable (a : Apart d J P Q)
include a
theorem symm : Apart d J Q P := ⟨a.disj.symm,fun _ h => (a.cuts _ h).symm⟩
theorem mono (p : S ⊆ P) (q : T ⊆ Q) : Apart d J S T :=
  ⟨a.disj.mono p q,fun _ h => (a.cuts _ h).imp (·.mono_left p) (·.mono_left q)⟩
theorem left (p : S ⊆ P) : Apart d J S Q := a.mono p (Subset.refl _)
theorem right (q : T ⊆ Q) : Apart d J P T := a.mono (Subset.refl _) q
theorem union (b : Apart d J P R) : Apart d J P (Q ∪ R) := by
  refine ⟨disjoint_union_right.mpr ⟨a.disj,b.disj⟩,?_⟩
  intro h hh
  rw [disjoint_union_left]
  exact or_and_left.mpr ⟨a.cuts _ hh,b.cuts _ hh⟩
theorem join (b : Apart d J R Q) : Apart d J (P ∪ R) Q := (a.symm.union b.symm).symm
theorem inl : i ∈ P → i ∉ Q := fun e => disjoint_left.mp a.disj e
theorem inr : i ∈ Q → i ∉ P := fun e => disjoint_right.mp a.disj e

end Apart

variable [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]

def Sharp (d : Dual V W) (J P : Finset V) (m : V → V) :=
  ∀ k ∈ J, (P ∩ d.inside k).Nonempty → (ports (P ∩ d.inside k) m).card = 1

def Solid (d : Dual V W) (A : Mat V K) (J P : Finset V) :=
  ∃ m, Match (d.Tight A) P m ∧ Sharp d J P m

def Loose (d : Dual V W) (A : Mat V K) (J P : Finset V) (x : V) :=
  ∃ m, OpenRoute d A J x ⟨P,m⟩

def Firm (d : Dual V W) (A : Mat V K) (J P : Finset V) (x : V) (allow : Finset V) :=
  ∃ m, Locked d A J x allow ⟨P,m⟩

theorem Sharp.thin (h : Sharp d J P m) (k : V) (hk : k ∈ J) :
    (ports (P ∩ d.inside k) m).card ≤ 1 := by
  by_cases ne : (P ∩ d.inside k).Nonempty
  · exact (h _ hk ne).le
  rw [not_nonempty_iff_eq_empty.mp ne]; simp [ports]

theorem Sharp.union (h : Sharp d J P m) (g : Sharp d J Q m) (a : Apart d J P Q) :
    Sharp d J (P ∪ Q) m := by
  intro k hk he
  rcases a.cuts _ hk with hp|hq
  · have e : (P ∪ Q) ∩ d.inside k = Q ∩ d.inside k := by grind
    rw [e] at he ⊢; exact g k hk he
  · have e : (P ∪ Q) ∩ d.inside k = P ∩ d.inside k := by grind
    rw [e] at he ⊢; exact h k hk he

theorem Sharp.congr (h : Sharp d J P m) (e : ∀ i ∈ P, n i = m i) : Sharp d J P n := by
  intro k hk he
  rw [ports_eq (fun i hi => e i (mem_inter.mp hi).1)]
  exact h k hk he

theorem OpenRoute.new_sharp (h : OpenRoute d A J x ⟨P,m⟩)
    (e : ∀ i ∈ P, i ≠ x → n i = m i) (q : n x ∉ P) : Sharp d J P n := by
  intro k hk he
  have z : m x = x := h.hole
  rw [ports_extend (x := x) (n := m)
    (fun i hi => e i (mem_inter.mp hi).1) (by grind) (by grind)]
  exact h.sharp k hk he

theorem Firm.loose (a : Firm d A J P x S) : Loose d A J P x := by
  obtain ⟨m,h⟩ := a
  exact ⟨m,h.toOpenRoute⟩
theorem Firm.narrow (a : Firm d A J P x S) (h : T ⊆ S) : Firm d A J P x T := by
  obtain ⟨m,g⟩ := a
  exact ⟨m,g.narrow h⟩
theorem Loose.mem (a : Loose d A J P x) : x ∈ P := a.choose_spec.mem
theorem Loose.odd (a : Loose d A J P x) : P.card % 2 = 1 := a.choose_spec.odd
theorem Firm.mem (a : Firm d A J P x S) : x ∈ P := a.loose.mem

theorem Firm.point (d : Dual V W) (A : Mat V K) (J S : Finset V) (i : V) :
    Firm d A J {i} i S := by
  refine ⟨id,⟨by simp,rfl,by simp,?_⟩,?_⟩
  · intro k _ h
    have : ({i} : Finset V) ∩ d.inside k = {i} := by
      obtain ⟨j,hj⟩ := h; grind
    simp [this,ports]
  · intro m _ _
    have h : ports {i} m = {i} := by grind
    simp [h]

theorem Solid.empty (d : Dual V W) (A : Mat V K) (J : Finset V) : Solid d A J ∅ :=
  ⟨id,Match.empty ..,by simp [Sharp]⟩

theorem Solid.union (h : Solid d A J P) (g : Solid d A J Q) (a : Apart d J P Q) :
    Solid d A J (P ∪ Q) := by
  obtain ⟨m,h,h'⟩ := h
  obtain ⟨n,g,g'⟩ := g
  exact ⟨_,h.join g a.disj,(h'.congr (fun i hi => by simp [join,hi])).union
    (g'.congr (fun i hi => by simp [join,a.inr hi])) a⟩

theorem Solid.loose (h : Solid d A J P) (g : Loose d A J Q x) (a : Apart d J P Q) :
    Loose d A J (P ∪ Q) x := by
  have hx := g.mem
  obtain ⟨m,h,h'⟩ := h
  obtain ⟨n,g⟩ := g
  have e := a.inr hx
  refine ⟨join P m n,mem_union_right _ hx,?_,?_,?_⟩
  · have v : n x = x := g.hole
    simp [join,e,v]
  · change Match _ ((P ∪ Q).erase x) _
    rw [show (P ∪ Q).erase x = P ∪ Q.erase x by grind]
    exact h.join g.pm (a.disj.mono_right (erase_subset ..))
  · exact (h'.congr (fun i hi => by simp [join,hi])).union
      (Sharp.congr (show Sharp d J Q n from g.sharp) (fun i hi => by simp [join,a.inr hi])) a

theorem Loose.link (a : Alt A) (h : Loose d A J P x) (g : Loose d A J Q y)
    (ap : Apart d J P Q) (e : d.Tight A x y) : Solid d A J (P ∪ Q) := by
  have xp := h.mem
  have yq := g.mem
  have xq := ap.inl xp
  have yp := ap.inr yq
  obtain ⟨m,h⟩ := h
  obtain ⟨n,g⟩ := g
  let u := join (P.erase x) m n
  let v := LDMI.link x y u
  have f : Match (d.Tight A) (P.erase x ∪ Q.erase y) u :=
    h.pm.join g.pm (ap.disj.mono (erase_subset ..) (erase_subset ..))
  have z : Match (d.Tight A) (P ∪ Q) v := by
    have k := f.link (x := x) (y := y) (by grind) (by grind) (a.ne e.1) e (d.flip a e)
    rw [show insert x (insert y (P.erase x ∪ Q.erase y)) = P ∪ Q by grind] at k
    exact k
  refine ⟨v,z,Sharp.union (h.new_sharp ?_ ?_) (g.new_sharp ?_ ?_) ap⟩
  · intro i hi ne
    have ny : i ≠ y := by grind
    simp [v,LDMI.link,ne,ny,u,join,hi]
  · simpa [v] using yp
  · intro i hi ne
    have nx : i ≠ x := by grind
    simp [v,LDMI.link,ne,nx,u,join,ap.inr hi]
  · simpa [v] using xq

end LDMI
