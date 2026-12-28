import GMP.Panels.Replace

/-!
# Permitted exits (R1)

For a shell, the height is its tip level plus the number of changes
inside it. A descendant is occupied if this number is positive. The
proof first treats one parent-child link by the folded matching and
linear independence. It then propagates along a chain and compares
two nested sets of changes.
-/

namespace GMP.Panels.Permission

open Geometry UMP.Shell.Fold

variable {E X I A : Type}

structure Desc (E X : Type) where
  base : ℕ
  inside : Finset E
  node : X → Prop

/-- A fixed cofactor calculation at one shell. Only scanned positions are indexed. -/
structure Stage (E X : Type) extends Desc E X where
  coeff : X → Bit
  located : ∀ x, coeff x ≠ 0 → node x

def allowed (family : I → Desc E X) (t : ℕ) (a z : X) : Prop :=
  ∀ i, (family i).node z → (family i).base < t → (family i).node a

theorem allowed.refl (family : I → Desc E X) (t : ℕ) (a : X) : allowed family t a a :=
  fun _ h _ => h

/-- Raising the level and using a permitted exit can only shrink the list. -/
theorem allowed.persist {family : I → Desc E X} {t f : ℕ} {a z w : X}
    (h : allowed family t a z) (le : t ≤ f) (k : allowed family f z w) :
    allowed family t a w :=
  fun i hw hi => h i (k i hw (hi.trans_le le)) hi

theorem allowed.shrinks {family : I → Desc E X} {t f : ℕ} {a z w : X}
    (h : allowed family t a z) (le : t ≤ f) (no : ¬ allowed family t a w) :
    ¬ allowed family f z w :=
  fun k => no (h.persist le k)

variable [DecidableEq E]

def Desc.height (K : Desc E X) (Q : Finset E) := K.base + (Q ∩ K.inside).card

def Desc.busy (K : Desc E X) (Q : Finset E) := K.base < K.height Q

theorem Desc.busy_iff (K : Desc E X) (Q : Finset E) :
    K.busy Q ↔ (Q ∩ K.inside).Nonempty := by
  rw [busy,height,Nat.lt_add_right_iff_pos,Finset.card_pos]

/-- A chain link. The last two fields distinguish the directions of the
implication. Landing in the child comes from one crossing. Being forced
to land there comes from the strict date and the change of basis. -/
structure Link (Q : Finset E) (P C : Stage E X) : Prop where
  inside : C.inside ⊆ P.inside
  node : ∀ x, C.node x → P.node x
  bound : C.busy Q → C.height Q ≤ P.height Q
  enters : ∀ x, P.coeff x ≠ 0 → C.node x →
    C.busy Q ∧ C.height Q = P.height Q ∧ C.coeff x ≠ 0
  forced : C.busy Q → C.height Q = P.height Q → ∀ x, P.coeff x ≠ 0 → C.node x

namespace Link

variable {Q : Finset E} {P C K : Stage E X}

theorem upper_busy (h : Link Q P C) (hc : C.busy Q) : P.busy Q := by
  rw [Desc.busy_iff] at hc ⊢
  obtain ⟨x,hx⟩ := hc
  exact ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,h.inside (Finset.mem_inter.mp hx).2⟩⟩

theorem trans (h : Link Q P C) (k : Link Q C K) : Link Q P K := by
  refine ⟨k.inside.trans h.inside,fun x hx => h.node x (k.node x hx),
      fun hk => (k.bound hk).trans (h.bound (k.upper_busy hk)),?_,?_⟩
  · intro x hx hk
    obtain ⟨_,e,hc⟩ := h.enters x hx (k.node x hk)
    obtain ⟨u,r,b⟩ := k.enters x hc hk
    exact ⟨u,r.trans e,b⟩
  · intro hk eq x hx
    have hc := k.upper_busy hk
    have e := le_antisymm (h.bound hc) (eq ▸ k.bound hk)
    exact k.forced hk (eq.trans e.symm) x (h.enters x hx (h.forced hc e x hx)).2.2

theorem chain (h : Relation.TransGen (Link Q) P C) : Link Q P C := by
  induction h with
  | single h => exact h
  | tail _ k ih => exact ih.trans k

theorem common (h : Link Q P C) {x y : X} (hx : P.coeff x ≠ 0) (hy : P.coeff y ≠ 0) :
    C.node x ↔ C.node y := by
  constructor
  · intro h₁
    obtain ⟨u,e,_⟩ := h.enters x hx h₁
    exact h.forced u e y hy
  · intro h₂
    obtain ⟨u,e,_⟩ := h.enters y hy h₂
    exact h.forced u e x hx

end Link

section Local

variable {Q : Finset E} {P C : Stage E X} {D : ℕ} [DecidableEq A]

/-- A child's position after reversing the current date. -/
inductive Exit (F : Frame D A) (t : ℕ) (v : A → Bit) : Prop where
  | first (ht : t = F.start) (hv : v = named F.first)
  | moved (g : Gate D A) (hg : g ∈ F.gates) (early : g.t + g.u < D)
      (ht : t = g.u) (hv : v = named g.low)

theorem Exit.bound {F : Frame D A} {t : ℕ} {v : A → Bit} (e : Exit F t v) :
    t ≤ F.height := by
  cases e with
  | first ht _ => exact ht.trans_le F.start_le
  | moved _ hg _ ht _ => exact ht.trans_le (F.child_le hg)

theorem Exit.span {F : Frame D A} {t : ℕ} {v v' : A → Bit} (e : Exit F t v)
    (hv : F.Expansion v') (eq : t = F.height) : ∃ c : Bit, v' = c • v := by
  cases e with
  | first ht h => rw [h]; exact hv.inherited (ht.symm.trans eq)
  | moved _ hg early ht h => rw [h]; exact hv.child hg early (ht.symm.trans eq)

/-- Cofactors at a unique crossing have the corresponding height.
A nonzero cofactor at a position of the child requires its local
cofactor too, by summing the matching terms inside the cut first. -/
structure Crossing (Q : Finset E) (P C : Stage E X) (L : X → ℕ) : Prop where
  inner : C.inside ⊆ P.inside
  below : ∀ x, C.node x → P.node x
  parent : ∀ x, P.coeff x ≠ 0 → L x = P.height Q
  child : ∀ x, C.coeff x ≠ 0 → C.base < L x ∧ L x = C.height Q
  factor : ∀ x, P.coeff x ≠ 0 → C.node x → C.coeff x ≠ 0

variable [Fintype X]

/-- An occupied child in the calculation supplies a link. An unoccupied
child has no scanned cofactor at its split tip. -/
theorem Crossing.link {L : X → ℕ} (cross : Crossing Q P C L)
    {u : X → A → Bit} (ind : LinearIndependent Bit u)
    (use : C.busy Q → ∃ (D : ℕ) (F : Frame D A),
      F.height = P.height Q ∧
      F.Expansion (∑ x, P.coeff x • u x) ∧
      Exit F (C.height Q) (∑ x, C.coeff x • u x)) : Link Q P C := by
  refine ⟨cross.inner,cross.below,?_,?_,?_⟩
  · intro hc
    obtain ⟨_,_,he,_,exit⟩ := use hc
    exact exit.bound.trans_eq he
  · intro x hx node
    have nz := cross.factor x hx node
    obtain ⟨hl,eq⟩ := cross.child x nz
    exact ⟨hl.trans_eq eq,eq.symm.trans (cross.parent x hx),nz⟩
  · intro hc eq
    obtain ⟨_,_,he,exp,exit⟩ := use hc
    obtain ⟨_,span⟩ := exit.span exp (eq.trans he.symm)
    exact child_support ind span C.located

end Local

/-- The number of already chosen changes outside a fixed child cannot
decrease when the entire set of changes is enlarged. -/
theorem outside {H K : Desc E X} {Q R : Finset E}
    (inside : K.inside ⊆ H.inside) (sub : Q ⊆ R)
    (eq : K.height R = H.height R) : H.height Q ≤ K.height Q := by
  have left (S : Finset E) : (S ∩ H.inside) ∩ K.inside = S ∩ K.inside := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr inside]
  have count (S : Finset E) := Finset.card_sdiff_add_card_inter (S ∩ H.inside) K.inside
  have old := count Q
  have new := count R
  rw [left] at old new
  have ho := Finset.card_le_card (Finset.sdiff_subset_sdiff_left K.inside
    (Finset.inter_subset_inter sub (Finset.Subset.refl H.inside)))
  unfold Desc.height at eq ⊢
  omega

def Profile (family : I → Desc E X) (Q : Finset E) (P : Stage E X) : Prop :=
  ∀ i, ∃ C : Stage E X, C.toDesc = family i ∧ Link Q P C

namespace Profile

variable {family : I → Desc E X} {Q R : Finset E} {P P' : Stage E X}
  {x a z : X} {t : ℕ}

theorem support (h : Profile family Q P) (hx : P.coeff x ≠ 0)
    (hz : P.coeff z ≠ 0) (allow : allowed family t a z) : allowed family t a x := by
  intro i hi ht
  obtain ⟨_,e,link⟩ := h i
  apply allow i _ ht
  rw [← e] at hi ⊢
  exact (link.common hx hz).mp hi

/-- R1 for a nested exchange from the same root. The actual exit at each
stage can be any nonzero scanned coordinate of its terminal cofactor. -/
theorem extension (old : Profile family Q P) (new : Profile family R P')
    (root : P'.toDesc = P.toDesc) (sub : Q ⊆ R)
    (ha : P.coeff a ≠ 0) (hz : P'.coeff z ≠ 0) :
    allowed family (P.height Q) a z := by
  intro i node low
  obtain ⟨C,e,link⟩ := old i
  obtain ⟨K,k,later⟩ := new i
  rw [← k] at node
  have eq := (later.enters z hz node).2.1
  rw [root,k,← e] at eq
  rw [← e] at low
  have ub := outside link.inside sub eq
  have busy : C.busy Q := low.trans_le ub
  rw [← e]
  exact link.forced busy (le_antisymm (link.bound busy) ub) a ha

end Profile

end GMP.Panels.Permission
