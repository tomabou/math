import NR53.RibbonRead

/-! Translate index comparisons in the packet into the order of one, two or three logical stamps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Wedge.Spin.Fold Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L G : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n}
variable {xs ys zs : List (Stamp n)} {b c v : Stamp n}
open Reader
variable {S : Set (Fin n)}

section
open Branched Branched.Reduce
variable {vs ws : List (Slip F (Fin n))} {t₀ t₁ : Replace.Packet F}
  {m : ℕ} {κ : Wedge.Spin.Archive F (Fin n)}
variable [DecidableEq F] {t : Replace.Packet F} {k₀ k₁ k₂ : ℕ} {x : Slip F (Fin n)}

structure AtRank (n : ℕ) (t : Replace.Packet F) (k : ℕ) (b : Stamp n) : Prop where
  area : Peel.zone n t k = b.1
  pin : (fetch t k).1.1 = b.2.val

theorem ranked (h : Note n (fetch t k₀) x) : AtRank n t k₀ (stamp x) :=
  ⟨Set.ext h.area,h.pin⟩

theorem first_rank (q : Read (orderTag n t) 0 vs) (s : k₀ < vs.length) :
    ∃ b, AtRank n t k₀ b ∧ b ∈ vs.map stamp := by
  induction vs with
  | nil => simp at s
  | cons x vs ih =>
    rw [Read,Nat.zero_add,has_note] at q
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ s) with rfl|d
    · exact ⟨_,ranked q.1.2,List.mem_cons_self ..⟩
    obtain ⟨b,e,h⟩ := ih q.2 d
    exact ⟨_,e,List.mem_cons_of_mem _ h⟩

theorem pair_rank (q : Read (orderTag n t) 0 vs) (r : k₀ < k₁) (s : k₁ < vs.length) :
    ∃ b c, AtRank n t k₁ b ∧ AtRank n t k₀ c ∧ [b,c].Sublist (vs.map stamp) := by
  induction vs with
  | nil => simp at s
  | cons x vs ih =>
    rw [Read,Nat.zero_add,has_note] at q
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ s) with rfl|d
    · obtain ⟨b,e,h⟩ := first_rank q.2 r
      exact ⟨_,_,ranked q.1.2,e,.cons_cons _ (List.singleton_sublist.mpr h)⟩
    obtain ⟨b,c,e,h,l⟩ := ih q.2 d
    exact ⟨_,_,e,h,.cons _ l⟩

theorem three_rank (q : Read (orderTag n t) 0 vs) (o : k₀ < k₁) (r : k₁ < k₂)
    (s : k₂ < vs.length) :
    ∃ b c v, AtRank n t k₂ b ∧ AtRank n t k₁ c ∧ AtRank n t k₀ v ∧
      [b,c,v].Sublist (vs.map stamp) := by
  induction vs with
  | nil => simp at s
  | cons x vs ih =>
    rw [Read,Nat.zero_add,has_note] at q
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ s) with rfl|d
    · obtain ⟨b,c,e,h,l⟩ := pair_rank q.2 o r
      exact ⟨_,_,_,ranked q.1.2,e,h,.cons_cons _ l⟩
    obtain ⟨b,c,v,e,h,l,m⟩ := ih q.2 d
    exact ⟨_,_,_,e,h,l,.cons _ m⟩

end

/-! In reverse postorder, equality of the two row sets and pivot colors forces every intermediate wide record onto that same interval. -/
theorem agree_rows (e : rows γ L = rows γ G) : agree γ L G :=
  fun i h t => (in_rows.mp (e ▸ in_rows.mpr ⟨h,t⟩ : i ∈ rows γ G)).1

theorem Ribbon.live (u : Ribbon γ L xs) (p : b ∈ xs) (g : ¬Tiny b.1) :
    b.2 ∈ b.1 ∧ IndexStack.wide b.2 b.1 ∧ ∃ i, i ∈ b.1 ∧ γ i = true := by
  obtain ⟨h,q,_⟩ := u.inside p
  have z := wide_of_shape h g
  exact ⟨h,z,has_row h q z⟩

theorem Ribbon.same (u : Ribbon γ L xs) (g : ∀ b ∈ xs, ¬Tiny b.1)
    (p : [b,c].Sublist xs) (e : rows γ b.1 = rows γ c.1) (t : γ b.2 = γ c.2) :
    c.1 ⊆ b.1 ∧ b.2 = c.2 := by
  have y : c ∈ xs := p.subset (by simp)
  obtain ⟨_,z,i,h,r⟩ := u.live y (g _ y)
  have f := u.pair p (agree_rows e.symm i h r) h
  refine ⟨f.1,?_⟩
  rcases f.2 z (agree_rows e) with a|⟨l,v⟩
  · exact a.symm
  simp [t,l] at v

theorem Ribbon.convex (u : Ribbon γ L xs) (g : ∀ b ∈ xs, ¬Tiny b.1)
    (p : [b,c,v].Sublist xs) (e : rows γ b.1 = rows γ v.1) (t : γ b.2 = γ v.2) :
    rows γ b.1 = rows γ c.1 ∧ γ b.2 = γ c.2 := by
  have y : v ∈ xs := p.subset (by simp)
  have m : c ∈ xs := p.subset (by simp)
  obtain ⟨_,r,i,hi,qi⟩ := u.live y (g _ y)
  obtain ⟨_,s,j,hj,qj⟩ := u.live m (g _ m)
  have z := u.spine p (agree_rows e.symm _ hi qi) hi
  have a : [c,v].Sublist xs := (List.Sublist.cons b (.refl _)).trans p
  have w := u.pair a hj (agree_rows e _ (z.1 hj) qj)
  have x : rows γ b.1 = rows γ c.1 :=
    Subset.antisymm (by rw [e];exact rows_sub w.1) (rows_sub z.1)
  refine ⟨x,?_⟩
  have l := z.2 s (agree_rows x)
  have h := w.2 r (agree_rows (x.symm.trans e))
  unfold linked at l h
  grind

/-! Group by the set of row indices and the old pivot color. The full pivot address is then forced. These keys are used in proofs only. -/
section
open Branched Branched.Reduce
variable {vs ws : List (Slip F (Fin n))} {t₀ t₁ : Replace.Packet F}
  {m : ℕ} {κ : Wedge.Spin.Archive F (Fin n)}
variable [DecidableEq F] {t : Replace.Packet F} {k₀ k₁ k₂ : ℕ} {x : Slip F (Fin n)}
variable {lit : Mem Bool} {d₀ : ℕ}

section

def colors (n : ℕ) (lit : Mem Bool) (i : Fin n) := lit i.val

abbrev Badge (n : ℕ) := Finset (Fin n) × Bool

def badge (n : ℕ) (lit : Mem Bool) (t : Replace.Packet F) (k : ℕ) : Badge n :=
  (rows (colors n lit) (Peel.zone n t k),lit (fetch t k).1.1)

def Compact (n : ℕ) (lit : Mem Bool) (t : Replace.Packet F) :=
  ∃ (L : Set (Fin n)) (vs : List (Slip F (Fin n))), Stack n t vs ∧
    Ribbon (colors n lit) L (vs.map stamp) ∧ ∀ b ∈ vs.map stamp, ¬ Tiny b.1

theorem AtRank.badge_eq (e : AtRank n t k₀ b) (lit : Mem Bool) :
    badge n lit t k₀ = (rows (colors n lit) b.1,colors n lit b.2) := by
  rw [badge,e.area,e.pin];rfl

namespace Compact
variable (g : Compact n lit t)
include g

theorem live (w : k₀ < t.1) :
    (∃ j, j ∈ Peel.zone n t k₀ ∧ IndexStack.wide j (Peel.zone n t k₀)) ∧
      ∃ i : Fin n, i ∈ Peel.zone n t k₀ ∧ lit i.val = true := by
  obtain ⟨_,_,a,h,e⟩ := g
  obtain ⟨b,u,v⟩ := first_rank a.2 (w.trans_eq a.1)
  rw [u.area]
  obtain ⟨p,z,s⟩ := h.live v (e _ v)
  exact ⟨⟨_,p,z⟩,s⟩

theorem nested (w : k₁ < t.1) (d : k₀ < k₁) (p : i ∈ Peel.zone n t k₀)
    (q : i ∈ Peel.zone n t k₁) : Peel.zone n t k₀ ⊆ Peel.zone n t k₁ := by
  obtain ⟨_,_,a,h,_⟩ := g
  obtain ⟨b,c,u,v,y⟩ := pair_rank a.2 d (w.trans_eq a.1)
  rw [u.area] at q ⊢
  rw [v.area] at p ⊢
  exact (h.pair y q p).1

theorem same (w : k₁ < t.1) (d : k₀ ≤ k₁) (m : badge n lit t k₀ = badge n lit t k₁) :
    Peel.zone n t k₀ ⊆ Peel.zone n t k₁ ∧ (fetch t k₀).1.1 = (fetch t k₁).1.1 := by
  rcases d.eq_or_lt with rfl|d
  · exact ⟨Set.Subset.rfl,rfl⟩
  obtain ⟨_,_,a,h,e⟩ := g
  obtain ⟨b,c,u,v,y⟩ := pair_rank a.2 d (w.trans_eq a.1)
  rw [u.badge_eq,v.badge_eq] at m
  rw [u.area,v.area,u.pin,v.pin]
  obtain ⟨r,s⟩ := Prod.mk.inj m.symm
  have l := h.same e y r s
  exact ⟨l.1,congrArg Fin.val l.2.symm⟩

theorem convex (w : k₂ < t.1) (p : k₀ ≤ k₁) (d : k₁ ≤ k₂)
    (m : badge n lit t k₀ = badge n lit t k₂) : badge n lit t k₀ = badge n lit t k₁ := by
  rcases p.eq_or_lt with rfl|p
  · rfl
  rcases d.eq_or_lt with rfl|d
  · exact m
  obtain ⟨_,_,a,h,e⟩ := g
  obtain ⟨b,c,v,l,u,r,y⟩ := three_rank a.2 p d (w.trans_eq a.1)
  rw [l.badge_eq,r.badge_eq] at m
  rw [r.badge_eq,u.badge_eq]
  obtain ⟨f,s⟩ := Prod.mk.inj m.symm
  have z := h.convex e y f s
  exact m.trans (Prod.ext z.1 z.2)

end Compact

end

/-! A laminar family on d rows gives at most 4d+2 distinct (row set, pivot color) keys. -/
section

def signatures (n : ℕ) (lit : Mem Bool) (t : Replace.Packet F) :=
  (range t.1).image (badge n lit t)

def rowSet (n : ℕ) (lit : Mem Bool) := univ.filter (fun i : Fin n => lit i.val = true)

namespace Compact
variable (g : Compact n lit t)
include g

theorem laminar : Contacts.Laminar ((signatures n lit t).image Prod.fst) := by
  intro X p Y q i u v
  obtain ⟨b,x,rfl⟩ := mem_image.mp p
  obtain ⟨c,y,rfl⟩ := mem_image.mp q
  obtain ⟨j,m,rfl⟩ := mem_image.mp x
  obtain ⟨k,l,rfl⟩ := mem_image.mp y
  have r : i ∈ Peel.zone n t j := (in_rows.mp u).1
  have s : i ∈ Peel.zone n t k := (in_rows.mp v).1
  rcases lt_trichotomy j k with a|rfl|a
  · exact .inl (rows_sub (g.nested (mem_range.mp l) a r s))
  · exact .inl Subset.rfl
  exact .inr (rows_sub (g.nested (mem_range.mp m) a s r))

theorem bounded : (signatures n lit t).card ≤ 4*(rowSet n lit).card + 2 := by
  let b := signatures n lit t
  have l : b ⊆ (b.image Prod.fst) ×ˢ (univ : Finset Bool) := by
    exact fun x e => mem_product.mpr ⟨mem_image.mpr ⟨x,e,rfl⟩,mem_univ _⟩
  have w : ∀ X ∈ b.image Prod.fst, X ⊆ rowSet n lit := by
    intro X e
    obtain ⟨u,v,rfl⟩ := mem_image.mp e
    obtain ⟨j,h,rfl⟩ := mem_image.mp v
    exact fun i d => mem_filter.mpr ⟨mem_univ _,(in_rows.mp d).2⟩
  have m := g.laminar.count w
  have z := card_le_card l
  simp only [card_product,card_univ,Fintype.card_bool,b] at z
  omega

end Compact

theorem move_bound (g : Compact n lit t₀) (w : t₁.1 = t₀.1)
    (y : t₁.2.1.2 = t₀.2.1.2) (m : t₁.2.2 = t₀.2.2) : Compact n lit t₁ := by
  obtain ⟨L,vs,⟨h,f⟩,v,r⟩ := g
  have b : orderTag n t₁ = orderTag n t₀ := by
    unfold orderTag boundPacket
    rw [w,y,m]
  exact ⟨L,vs,⟨w.trans h,b.symm ▸ f⟩,v,r⟩

end

end

end NR53.Phys.Bands
