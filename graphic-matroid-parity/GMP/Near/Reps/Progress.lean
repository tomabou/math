import GMP.Near.Reps.Messages

/-!
# The mutable cache over all fifth-axis trees

One node owns two representative slots. Its certificate also
requires cross-edge records joining the representatives of its
children, and, when requested, its root records.
-/

namespace GMP.Near.Reps

open GMP.Cost GMP.Near.Cell

def picks (d : Chart) (t : Sparse) (u : Node) := slots t (key d.1 u)
def save (d : Chart) (t : Sparse) (u : Node) (q : Picks) := write t (key d.1 u) q
def room (d : Chart) (t : Sparse) := t.size = 2*Cell.count d.1

structure AtNode (d : Chart) (p : Palette) (t : Sparse) (Q : Request) (R : Reports)
    (u : Node) : Prop where
  summary : Summary d p u (picks d t u)
  reps : u.2 = root d.1 → Q (number d.1 u.1) → ∀ i, Has (picks d t u) i →
    Witness R p true (number d.1 u.1) i i
  cross : 0 < u.2.1 → ∀ i j, Has (picks d t (left u)) i → Has (picks d t (right u)) j →
    Witness R p false (number d.1 u.1) i j

structure Cache (d : Chart) (p : Palette) (t : Sparse) (Q : Request) (R : Reports) : Prop where
  size : room d t
  data : ∀ u, Cell.Legal d.1 u → AtNode d p t Q R u

variable {d : Chart} {p : Palette} {t : Sparse} {Q : Request} {R T : Reports}
  {u v : Node} {i j c k : ℕ} {q : Picks}

theorem room.save (h : room d t) (u : Node) (q : Picks) : room d (Reps.save d t u q) :=
  size_write.trans h

theorem room.hit (h : room d t) (g : Cell.Legal d.1 u) (q : Picks) :
    picks d (Reps.save d t u q) u = q := slots_hit h g.small

theorem skip (g : Cell.Legal d.1 u) (h : Cell.Legal d.1 v) (ne : v ≠ u) :
    picks d (Reps.save d t u q) v = picks d t v :=
  slots_keep (fun e => ne (h.eq g e.symm))

theorem AtNode.extend (h : AtNode d p t Q R u) (f : Extends R T) : AtNode d p t Q T u :=
  ⟨h.summary,fun e a i hi => (h.reps e a i hi).extend f,
    fun pos i j hi hj => (h.cross pos i j hi hj).extend f⟩

theorem Cache.extend (h : Cache d p t Q R) (f : Extends R T) : Cache d p t Q T :=
  ⟨h.size,fun u v => (h.data u v).extend f⟩

theorem Cache.empty (d : Chart) (Q : Request) (R : Reports) :
    Cache d (empty (Cell.length d)) (Geo.blank (2*Cell.count d.1)) Q R := by
  refine ⟨rfl,fun u _ => ⟨Summary.empty d u,?_,?_⟩⟩
  · intro _ _ i hi
    simp [Has,picks,slots] at hi
  intro _ i _ hi
  simp [Has,picks,slots] at hi

theorem Cache.miss (h : Cache d p t Q R) (g : Cell.Legal d.1 u)
    (miss : ¬covers (point d i) i u) (c : ℕ) : AtNode d (change p i c) t Q R u := by
  have w := h.data u g
  refine ⟨w.summary.untouched miss c,?_,?_⟩
  · intro eq yes j hj
    have ne := away miss (w.summary.inside _ hj).2.1
    exact (w.reps eq yes j hj).keep ne ne c
  intro pos j k hj hk
  obtain ⟨a,b⟩ := g.children pos
  have l := (h.data _ a).summary.inside _ hj
  have r := (h.data _ b).summary.inside _ hk
  exact (w.cross pos j k hj hk).keep
    (away miss (left_inside pos l).2.1) (away miss (right_inside pos r).2.1) c

theorem AtNode.elsewhere (h : AtNode d p t Q R v) (a : Cell.Legal d.1 u)
    (b : Cell.Legal d.1 v) (ne : v ≠ u)
    (sep : 0 < v.2.1 → left v ≠ u ∧ right v ≠ u) (q : Picks) :
    AtNode d p (Reps.save d t u q) Q R v := by
  constructor
  · rw [skip a b ne]
    exact h.summary
  · rw [skip a b ne]
    exact h.reps
  intro pos
  obtain ⟨l,r⟩ := b.children pos
  rw [skip a l (sep pos).1,skip a r (sep pos).2]
  exact h.cross pos

end GMP.Near.Reps

/-!
# Recompute one frame from its two children
-/

namespace GMP.Near.Reps

open GMP.Cost GMP.Near.Cell

def Done (d : Chart) (i k : ℕ) (u : Node) :=
  covers (point d i) i u → step d.1 u < k

structure Progress (d : Chart) (p : Palette) (t : Sparse) (Q : Request) (R : Reports)
    (i k : ℕ) : Prop where
  size : room d t
  data : ∀ u, Cell.Legal d.1 u → Done d i k u → AtNode d p t Q R u

def recompute (d : Chart) (p : Palette) (t : Sparse) (i : ℕ) (u : Node) : Frame :=
  if u.2.1 = 0 then (number d.1 u.1,single p i,(0,0),(0,0))
  else
    let l := picks d t (left u)
    let r := picks d t (right u)
    (number d.1 u.1,unite (hue p) l r,l,r)

structure Picture (d : Chart) (p : Palette) (t : Sparse) (u : Node) (f : Frame) : Prop where
  key : f.1 = number d.1 u.1
  self : Summary d p u f.2.1
  children : 0 < u.2.1 → f.2.2.1 = picks d t (left u) ∧ f.2.2.2 = picks d t (right u)
  safe : AllSafe d p f

variable {d : Chart} {p : Palette} {t : Sparse} {Q : Request} {R T : Reports}
  {u v : Node} {i j c k : ℕ} {q : Picks} {f : Frame}

theorem Cache.begin (h : Cache d p t Q R) (i c : ℕ) :
    Progress d (change p i c) t Q R i 0 :=
  ⟨h.size,fun _ g y => h.miss g (fun a => Nat.not_lt_zero _ (y a)) c⟩

theorem Progress.finish (h : Progress d p t Q R i (changes d.1)) : Cache d p t Q R :=
  ⟨h.size,fun _ g => h.data _ g (fun _ => g.step_lt)⟩

theorem Done.children (a : Done d i k v) (pos : 0 < v.2.1) :
    Done d i k (left v) ∧ Done d i k (right v) := by
  obtain ⟨l,r⟩ := children_step d.1 pos
  constructor
  · intro x
    exact Nat.lt_of_succ_lt (l.trans_lt (a ((covers_child pos).mpr (Or.inl x))))
  intro x
  exact Nat.lt_of_succ_lt (r.trans_lt (a ((covers_child pos).mpr (Or.inr x))))

theorem Progress.picture (h : Progress d p t Q R i k) (g : Cell.Legal d.1 u)
    (hi : i < Cell.length d) (hit : covers (point d i) i u) (atStep : step d.1 u = k) :
    Picture d p t u (recompute d p t i u) := by
  by_cases eq : u.2.1 = 0
  · have a := Summary.single p hi hit eq
    rw [recompute,ite_eq_left eq]
    exact ⟨rfl,a,fun z => (z.ne' eq).elim,safe_all (a.located g) (Located.none d p _) (Located.none d p _)⟩
  have pos := Nat.pos_of_ne_zero eq
  obtain ⟨l,r⟩ := g.children pos
  obtain ⟨a,b⟩ := children_step d.1 pos
  have s := (h.data _ l (fun _ => Nat.lt_of_succ_le (a.trans atStep).le)).summary
  have w := (h.data _ r (fun _ => Nat.lt_of_succ_le (b.trans atStep).le)).summary
  have v := Summary.branch pos s w
  rw [recompute,ite_eq_right eq]
  exact ⟨rfl,v,fun _ => ⟨rfl,rfl⟩,safe_all (v.located g) (s.located l) (w.located r)⟩

theorem Picture.install (a : Picture d p t u f) (h : room d t) (g : Cell.Legal d.1 u)
    (sent : Sent Q R p f) : AtNode d p (save d t u f.2.1) Q R u := by
  constructor
  · rw [h.hit g]
    exact a.self
  · rw [h.hit g,← a.key]
    exact fun _ yes _ hi => sent.rep yes hi
  intro pos
  obtain ⟨l,r⟩ := g.children pos
  have ln : left u ≠ u := fun e => (Nat.succ_ne_self _) (by
    have w := (children_step d.1 pos).1
    rw [e] at w
    exact w)
  have rn : right u ≠ u := fun e => (Nat.succ_ne_self _) (by
    have w := (children_step d.1 pos).2
    rw [e] at w
    exact w)
  obtain ⟨x,y⟩ := a.children pos
  rw [skip g l ln,skip g r rn,← a.key,← x,← y]
  exact fun _ _ hi hj => sent.edge hi hj

end GMP.Near.Reps

namespace GMP.Near.Reps

open GMP.Cost GMP.Near.Cell

variable {d : Chart} {p : Palette} {t : Sparse} {Q : Request} {R T : Reports}
  {u v : Node} {i k : ℕ} {f : Frame}

theorem Progress.next (h : Progress d p t Q R i k) (g : Cell.Legal d.1 u)
    (hit : covers (point d i) i u) (atStep : step d.1 u = k)
    (a : Picture d p t u f) (grow : Extends R T) (sent : Sent Q T p f) :
    Progress d p (save d t u f.2.1) Q T i (k+1) := by
  refine ⟨h.size.save _ _,?_⟩
  intro v valid done
  rcases eq_or_ne v u with rfl|ne
  · exact a.install h.size g sent
  have earlier : Done d i k v := by
    intro y
    apply lt_of_le_of_ne (Nat.le_of_lt_succ (done y))
    intro eq
    exact ne ((valid.path_eq y).symm.trans (by rw [eq,← atStep,g.path_eq hit]))
  have off : ∀ w, Done d i k w → w ≠ u := by
    intro w hw eq
    subst w
    exact (hw hit).ne atStep
  have prev := (h.data _ valid earlier).extend grow
  exact prev.elsewhere g valid ne (fun pos =>
    ⟨off _ (earlier.children pos).1,off _ (earlier.children pos).2⟩) _

def active (d : Chart) (i k : ℕ) := path d.1 (point d i) i k

theorem legal_active (d' : Proper d) (hi : i < Cell.length d) (k : ℕ) :
    Cell.Legal d.1 (active d i k) :=
  path_legal d'.exact (d'.low hi) (hi.trans_le d'.room) _

theorem Progress.frame (h : Progress d p t Q R i k) (d' : Proper d)
    (hi : i < Cell.length d) (hk : k < changes d.1) :
    Picture d p t (active d i k) (recompute d p t i (active d i k)) :=
  h.picture (legal_active d' hi k) hi (path_covers ..) (path_step _ _ _ hk)

theorem Progress.advance (h : Progress d p t Q R i k) (d' : Proper d)
    (hi : i < Cell.length d) (hk : k < changes d.1)
    (grow : Extends R T) (sent : Sent Q T p (recompute d p t i (active d i k))) :
    Progress d p (save d t (active d i k) (recompute d p t i (active d i k)).2.1)
      Q T i (k+1) :=
  h.next (legal_active d' hi k) (path_covers ..) (path_step _ _ _ hk)
    (h.frame d' hi hk) grow sent

end GMP.Near.Reps
