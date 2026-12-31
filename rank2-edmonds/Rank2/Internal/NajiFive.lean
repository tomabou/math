import Rank2.Internal.NajiDelete
/-! Reduction of the five-vertex base case to the pentagon. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open Set
variable {V : Type} {E : V → V → Prop} {v a b c d : V}

structure Frame (v a b c d : V) : Prop where
  va : v ≠ a
  vb : v ≠ b
  vc : v ≠ c
  vd : v ≠ d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  cover : ∀ i, i = v ∨ i = a ∨ i = b ∨ i = c ∨ i = d

theorem Frame.swap (f : Frame v a b c d) : Frame v b a c d :=
  ⟨f.vb,f.va,f.vc,f.vd,f.ab.symm,f.bc,f.bd,f.ac,f.ad,f.cd,fun i => by
    have := f.cover i; tauto⟩

theorem Frame.rev (f : Frame v a b c d) : Frame v a b d c :=
  ⟨f.va,f.vb,f.vd,f.vc,f.ab,f.ad,f.ac,f.bd,f.bc,f.cd.symm,fun i => by
    have := f.cover i; tauto⟩

theorem Frame.shift (f : Frame v a b c d) : Frame v a c b d :=
  ⟨f.va,f.vc,f.vb,f.vd,f.ac,f.ab,f.ad,f.bc.symm,f.cd,f.bd,fun i => by
    have := f.cover i; tauto⟩

theorem Frame.complete [Finite V] (h : Nat.card V = 5) (va : v ≠ a) (vb : v ≠ b)
    (ab : a ≠ b) : ∃ c d, Frame v a b c d := by
  have hn := ncard_compl_add_ncard ({v,a,b} : Set V)
  have he : ({v,a,b} : Set V).ncard = 3 := ncard_eq_three.mpr ⟨v,a,b,va,vb,ab,rfl⟩
  obtain ⟨c,d,cd,eq⟩ := ncard_eq_two.mp (show ({v,a,b} : Set V)ᶜ.ncard = 2 by omega)
  have hc : c ∈ ({v,a,b} : Set V)ᶜ := by rw [eq]; simp
  have hd : d ∈ ({v,a,b} : Set V)ᶜ := by rw [eq]; simp
  simp at hc hd
  refine ⟨c,d,va,vb,(Ne.symm hc.1),(Ne.symm hd.1),ab,(Ne.symm hc.2.1),(Ne.symm hd.2.1),
    (Ne.symm hc.2.2),(Ne.symm hd.2.2),cd,?_⟩
  intro i
  by_cases hi : i ∈ ({v,a,b} : Set V)
  · simp at hi; tauto
  · have hi' : i ∈ ({v,a,b} : Set V)ᶜ := hi
    rw [eq] at hi'
    simp at hi'; tauto

theorem Frame.dual (f : Frame v a b c d) (h : E a c ∧ E b d ↔ E a d ∧ E b c) :
    PairCut E v a b := by
  refine ⟨f.ab,f.va.symm,f.vb.symm,Rectangle.of_pair ?_⟩
  intro x hx y hy
  simp at hx hy
  have hx' : x = c ∨ x = d := by have := f.cover x; tauto
  have hy' : y = c ∨ y = d := by have := f.cover y; tauto
  rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl <;> tauto

theorem Frame.duo (f : Frame v a b c d) (p : Prime E) : ∃ x y, PairCut E v x y := by
  by_cases h : E a c ∧ E b d ↔ E a d ∧ E b c
  · exact ⟨a,b,f.dual h⟩
  by_cases i : E a b ∧ E c d ↔ E a d ∧ E c b
  · exact ⟨a,c,f.shift.dual i⟩
  refine ⟨a,d,f.rev.shift.dual ?_⟩
  rw [p.swap d c,p.swap d b]
  rw [p.swap c b] at i
  tauto

structure Pentagon (E : V → V → Prop) (v a b c d : V) : Prop extends Frame v a b c d where
  two : Two E v a b
  cdEdge : E c d
  acEdge : E a c
  bdEdge : E b d
  noAB : ¬E a b
  noAD : ¬E a d
  noBC : ¬E b c

theorem Frame.edge (f : Frame v a b c d) (p : Prime E) (h : Two E v a b) :
    E c a ∨ E c b := by
  obtain ⟨x,hc,hd,e⟩ := p.other c d f.cd
  have hv : x ≠ v := fun eq => h.excl f.ac.symm f.bc.symm (eq ▸ p.symm e)
  have : x = a ∨ x = b := by have := f.cover x; tauto
  rcases this with rfl|rfl
  · exact .inl e
  · exact .inr e

theorem Frame.extra (f : Frame v a b c d) (p : Prime E) (h : Two E v a b) :
    E c d := by
  have both (c d : V) (f : Frame v a b c d) (e : ¬E c d) : E c a ∧ E c b := by
    have hc := Two.of_prime p f.ac.symm f.bc.symm (fun i hi => by
      have hv : i ≠ v := fun eq => h.excl f.ac.symm f.bc.symm (eq ▸ p.symm hi)
      have hd : i ≠ d := fun eq => e (eq ▸ hi)
      have hn := (p.ne hi).symm
      have := f.cover i; tauto)
    exact ⟨hc.left,hc.right⟩
  by_contra en
  have ec := both c d f en
  have ed := both d c f.rev (mt p.symm en)
  apply p.twin f.cd
  intro i hi hj
  have : i = v ∨ i = a ∨ i = b := by have := f.cover i; tauto
  rcases this with rfl|rfl|rfl
  · exact iff_of_false (mt p.symm (h.excl f.ac.symm f.bc.symm))
      (mt p.symm (h.excl f.ad.symm f.bd.symm))
  · exact iff_of_true ec.1 ed.1
  · exact iff_of_true ec.2 ed.2

theorem Frame.separate (f : Frame v a b c d) (p : Prime E) (h : Two E v a b) :
    ¬((E c a ↔ E d a) ∧ (E c b ↔ E d b)) := by
  intro he
  apply p.twin f.cd
  intro i hi hj
  have : i = v ∨ i = a ∨ i = b := by have := f.cover i; tauto
  rcases this with rfl|rfl|rfl
  · exact iff_of_false (mt p.symm (h.excl f.ac.symm f.bc.symm))
      (mt p.symm (h.excl f.ad.symm f.bd.symm))
  · exact he.1
  · exact he.2

def Five (E : V → V → Prop) :=
  ∃ F : V → V → Prop, Via E F ∧ ∃ v a b c d, Pentagon F v a b c d

theorem Frame.finish (f : Frame v a b c d) (p : Prime E) (h : Two E v a b)
    (hac : E c a) (hbd : E d b) (had : ¬E d a) (hbc : ¬E c b) : Five E := by
  have he := f.extra p h
  by_cases hab : E a b
  · have vc := h.excl f.ac.symm f.bc.symm
    have vd := h.excl f.ad.symm f.bd.symm
    exact ⟨_,Via.refl.step v,v,a,b,c,d,f,h.at_pivot p,(flip_far vc d).mpr he,
      (p.flip v).symm ((flip_far vc a).mpr hac),(p.flip v).symm ((flip_far vd b).mpr hbd),
      fun e => (flip_on h.left h.right f.ab).mp e hab,
      fun e => had ((flip_far vd a).mp ((p.flip v).symm e)),
      fun e => hbc ((flip_far vc b).mp ((p.flip v).symm e))⟩
  · exact ⟨E,.refl,v,a,b,c,d,f,h,he,p.symm hac,p.symm hbd,hab,mt p.symm had,mt p.symm hbc⟩

theorem Frame.finish_asym (f : Frame v a b c d) (p : Prime E) (h : Two E v a b)
    (hac : E c a) (hbd : E d b) (had : ¬E d a) : Five E := by
  by_cases hbc : E c b
  · have ev := h.excl f.ad.symm f.bd.symm
    obtain ⟨F,q,g⟩ := f.finish (p.flip d) (h.change (mt p.symm ev))
      ((p.flip d).symm ((flip_far had c).mpr (p.symm hac)))
      ((flip_pivot p d b).mpr hbd) (mt (flip_pivot p d a).mp had)
      (fun e => (flip_on (p.symm (f.extra p h)) hbd f.bc.symm).mp e hbc)
    exact ⟨F,(Via.refl.step d).trans q,g⟩
  · exact f.finish p h hac hbd had hbc

theorem Frame.finish_all (f : Frame v a b c d) (p : Prime E) (h : Two E v a b) :
    Five E := by
  have g := f.edge p h
  have k := f.rev.edge p h
  have r := f.separate p h
  by_cases hc : E c a
  · by_cases hd : E d a
    · by_cases hi : E c b
      · exact f.swap.finish_asym p h.rev hi hd (by tauto)
      · exact f.rev.swap.finish_asym p h.rev (by tauto) hc hi
    · exact f.finish_asym p h hc (by tauto) hd
  · exact f.rev.finish_asym p h (by tauto) (by tauto) hc

theorem Prime.pentagon (p : Prime E) (h : Nat.card V = 5) : Five E := by
  have := p.finite
  obtain ⟨v,-⟩ := (Set.ncard_pos (s := (univ : Set V))).mp (by rw [ncard_univ]; omega)
  obtain ⟨a,ha⟩ := p.has v
  obtain ⟨b,hb,hab,-⟩ := p.other v a (p.ne ha)
  obtain ⟨c,d,f⟩ := Frame.complete h (p.ne ha) hb.symm hab.symm
  obtain ⟨x,y,r⟩ := f.duo p
  obtain ⟨F,q,i,j,k,t⟩ := r.degree2 p
  have g := q.prime p
  obtain ⟨l,m,u⟩ := Frame.complete h (g.ne t.left) (g.ne t.right) t.diff
  obtain ⟨G,s,w⟩ := u.finish_all g t
  exact ⟨G,q.trans s,w⟩

end Rank2.Internal.Naji
