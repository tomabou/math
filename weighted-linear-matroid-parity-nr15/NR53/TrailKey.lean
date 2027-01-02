import NR53.LevelTrunk
import NR53.RollLayer
import NR53.TrailMount
import NR53.TrailReset

/-! A single stack opening as a partition refinement. It preserves every frame outside the component being opened. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s r w : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k l : Fin n}
  {L G : Set (Fin n)} {a b root : Fin n → Fin n}
  {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {d : Plate F n} {P : FamilyOut F (Fin n)} {t : ℕ}

section

def fiber (a : Fin n → Fin n) (k : Fin n) := {i | a i = k}
def parts (γ : Fin n → Bool) (h : Fin n → Pile F) (a : Fin n → Fin n) :=
  ∀ k, a k = k → Tree γ h (fiber a k) k

structure Split (h h' : Fin n → Pile F) (a b : Fin n → Fin n) (j : Fin n) : Prop where
  fixed : ∀ i, a (a i) = a i
  lower : ∀ i, b (b i) = b i
  own : a j = j
  parent : ∀ i, a (b i) = a i
  outside : ∀ i, a i ≠ j → b i = a i ∧ h' i = h i
  room : ∀ i ∈ fiber a j, 0 < (h i).2.1
  head : ∀ i ∈ fiber a j, (Pile.top (h i)).2.1 = (b i).val
  prior : ∀ i ∈ fiber a j, Pile.Same (h' i) (Pile.pop (h i))

open PlateUse
theorem opening (q : ∀ i, a (a i) = a i) (z : Branch s p h a j d P t) :
    Split h (previous a j d h) a (pin a j d) j := by
  refine ⟨q,z.fixed_down q,z.fixed,fun i => z.parent i q,?_,z.points.exists_at,?_,?_⟩
  · intro i r
    simp [pin,previous,replacePart,r]
  · intro i l
    rw [z.points.head i l,Branch.down (show a i = j from l)]
  intro i l
  rw [Branch.prev i (show a i = j from l)]
  exact z.points.from_old i l

theorem reverse_same {u v : Pile F} (r : Pile.Same u v) : Pile.Same v u :=
  ⟨r.len.symm,r.height.symm,fun i l => (r.cells i (l.trans_eq r.height.symm)).symm⟩

theorem Seen.change (g : Seen h L j G k) (r : ∀ i ∈ L, Pile.Same (h i) (h' i)) :
    Seen h' L j G k := by
  induction g generalizing h' with
  | self => exact .self
  | @child h L G j m k p a b ih =>
    have t : childAt h' L m = childAt h L m := by
      ext i
      refine and_congr_right (fun l => ?_)
      rw [← (r i l).last (p _ l)]
    refine .child (k:=m) (fun i l => (p _ l).trans_eq (r _ l).height) (by rw [t];exact a) ?_
    rw [t]
    exact ih (fun i l => (r _ l.1).prev (p _ l.1))

end

/-! All earlier keys survive, including keys in components disjoint from the merged site. -/
namespace Split
variable (o : Split h h' a b j)

include o

theorem other (m : a k = k) (u : k ≠ j) : b k = k ∧ fiber b k = fiber a k := by
  have z := (o.outside k (m.trans_ne u)).1.trans m
  refine ⟨z,?_⟩
  ext i
  change b i = k ↔ a i = k
  refine ⟨fun f => (o.parent i).symm.trans ((congrArg a f).trans m),?_⟩
  intro l
  exact (o.outside i (l.trans_ne u)).1.trans l

theorem subset (k : Fin n) : fiber b k ⊆ fiber a (a k) :=
  fun i e => (o.parent i).symm.trans (congrArg a e)

theorem child (e : a k = j) : childAt h (fiber a j) k = fiber b k := by
  ext i
  change (a i = j ∧ (Pile.top (h i)).2.1 = k.val) ↔ b i = k
  refine ⟨fun l => Fin.ext ((o.head i l.1).symm.trans l.2),?_⟩
  intro l
  have m := (o.parent i).symm.trans ((congrArg a l).trans e)
  exact ⟨m,(o.head i m).trans (congrArg Fin.val l)⟩

theorem transport (k : Fin n) (l : a k ≠ j) :
    ∀ i ∈ fiber a (a k), Pile.Same (h' i) (h i) := by
  intro i r
  rw [(o.outside _ ((show a i = a k from r).trans_ne l)).2]
  exact Pile.Same.refl _

theorem sibling (f : b k = k) (l : a k ≠ j) :
    a k = k ∧ fiber b k = fiber a k ∧ ∀ i ∈ fiber a k, Pile.Same (h' i) (h i) := by
  have z := (o.outside _ l).1.symm.trans f
  exact ⟨z,(o.other z (z.symm.trans_ne l)).2,fun i u => o.transport k l i (by
    change a i = a k;rw [z];exact u)⟩

theorem inside (l : a k = j) :
    ∀ i ∈ fiber b k, Pile.Same (h' i) (Bands.lower h i) := by
  intro i u
  apply o.prior
  rw [← o.child l] at u
  exact u.1

theorem back (q : parts γ h a) : parts γ h' b := by
  intro k f
  by_cases l : a k = j
  · have e := o.child l
    have g := (q _ o.own).down (k:=k) (by rw [e];exact ⟨k,f⟩) o.room
    rw [e] at g
    exact g.change (fun i r => Or.inr (reverse_same (o.inside l i r)))
  obtain ⟨u,v,r⟩ := o.sibling f l
  rw [v]
  exact (q k u).change (fun i t => Or.inr (reverse_same (r i t)))

theorem carry (f : b k = k) (g : Seen h' (fiber b k) k G i) :
    Seen h (fiber a (a k)) (a k) G i := by
  by_cases l : a k = j
  · rw [l]
    refine .child (k:=k) o.room (by rw [o.child l];exact ⟨k,f⟩) ?_
    rw [o.child l]
    exact g.change (o.inside l)
  obtain ⟨u,v,r⟩ := o.sibling f l
  rw [u]
  rw [v] at g
  exact g.change r

end Split

/-! Characterize all distinct auxiliary addresses by the row set and original pivot. Only a wide root can introduce a new address. -/
section

abbrev Key (n : ℕ) := Finset (Fin n) × Fin n
def token (γ : Fin n → Bool) (a : Fin n → Fin n) (j : Fin n) : Key n :=
  (rows γ (fiber a j),j)

def marked (γ : Fin n → Bool) (h : Fin n → Pile F) (a : Fin n → Fin n) (z : Key n) :=
  ∃ L, Seen h (fiber a (a z.2)) (a z.2) L z.2 ∧ IndexStack.wide z.2 L ∧ z.1 = rows γ L

variable {z : Key n}

theorem marked_self (f : a j = j) (u : IndexStack.wide j (fiber a j)) :
    marked γ h a (token γ a j) := by
  refine ⟨fiber a j,?_,u,rfl⟩
  simp only [token,f]
  exact .self

namespace Split
variable (o : Split h h' a b j)
include o

theorem continues (u : marked γ h' b z) : marked γ h a z := by
  obtain ⟨L,r,g,e⟩ := u
  have t := o.carry (o.lower _) r
  rw [o.parent] at t
  exact ⟨L,t,g,e⟩

theorem lower_key (q : a k = j) (t : Seen h (fiber a j) j L k)
    (p : k ∈ L) : L = fiber a j ∧ k = j ∨ Seen h' (fiber b (b k)) (b k) L k := by
  cases t with
  | self => exact .inl ⟨rfl,rfl⟩
  | @child _ _ _ _ l _ u y v =>
    have f := v.sub p
    have a₀ : b k = l := Fin.ext ((o.head k f.1).symm.trans f.2)
    have m : a l = j := a₀ ▸ (o.parent k).trans q
    rw [o.child m] at v
    rw [a₀]
    exact Or.inr (v.change (fun i r => reverse_same (o.inside m i r)))

theorem one_new (u : parts γ h a) (w : marked γ h a z) :
    marked γ h' b z ∨ z = token γ a j ∧ IndexStack.wide j (fiber a j) := by
  obtain ⟨L,g,v,r⟩ := w
  have p := (g.hit (u _ (o.fixed _))).1
  by_cases m : a z.2 = j
  · rw [m] at g
    rcases o.lower_key m g p with ⟨t,e⟩|t
    · exact Or.inr ⟨Prod.ext (r.trans (congrArg _ t)) e,by rw [t,e] at v;exact v⟩
    exact Or.inl ⟨L,t,v,r⟩
  have e := (o.outside _ m).1
  refine Or.inl ⟨L,?_,v,r⟩
  rw [e,(o.other (o.fixed _) m).2]
  exact g.change (fun i r => reverse_same (o.transport _ m i r))

end Split

end

/-! A previous occurrence of the new key forces the child at the pivot to have exactly the same row set and pivot. -/
namespace Split
variable (o : Split h h' a b j)

include o

theorem prior_key (r : parts γ h a) (u : marked γ h' b (token γ a j)) :
    b j = j ∧ IndexStack.wide j (fiber b j) ∧ token γ b j = token γ a j := by
  obtain ⟨L,q,g,e⟩ := u
  change Seen h' (fiber b (b j)) (b j) L j at q
  change rows γ (fiber a j) = rows γ L at e
  have c := (o.back r) _ (o.lower j)
  have t : a (b j) = j := (o.parent j).trans o.own
  have z : fiber b (b j) ⊆ fiber a j := by simpa only [t] using o.subset (b j)
  have w := lift_wide g (q.hit c).1 q.sub (b j)
  have m : rows γ (fiber b (b j)) = rows γ (fiber a j) :=
    Subset.antisymm (rows_sub z) (by rw [e];exact rows_sub q.sub)
  have p := q.path c g (fun i v k => (in_rows.mp (show i ∈ rows γ L by
    rw [← e,← m]; exact in_rows.mpr ⟨v,k⟩)).1)
  have y : Seen h (fiber a j) j (fiber b (b j)) (b j) := by
    rw [← o.child t]
    exact .child o.room (by rw [o.child t]; exact ⟨j,rfl⟩) .self
  have f := y.path (r _ o.own) w (fun i v k =>
    (in_rows.mp (show i ∈ rows γ (fiber b (b j)) by rw [m];exact in_rows.mpr ⟨v,k⟩)).1)
  have eq : b j = j := Level.mid_link p f rfl
  rw [eq] at m w
  exact ⟨eq,w,Prod.ext m rfl⟩

end Split

/-! Associate every installed pair with a unique historical row set and pivot. A two-leg component has no such pair. -/
section
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
variable {g : E → Key n} {e f : E} {x y : V}

section

structure Registry (γ : Fin n → Bool) (h : Fin n → Pile F) (a : Fin n → Fin n)
    (T : Board F (Fin n) E V) (D : Trail V) (g : E → Key n) : Prop where
  unique : Function.Injective g
  valid : ∀ e, marked γ h a (g e)
  all : ∀ z, marked γ h a z → ∃ e, g e = z
  anchor : ∀ e, T.anchor (T.names.extra e false) = (g e).2
  current : ∀ k, a k = k → IndexStack.wide k (fiber a k) →
    ∃ e, g e = token γ a k ∧ T.Reusable D a k e

structure Matches (γ : Fin n → Bool) (s : Fin n → ℤ) (root : Fin n → Fin n) : Prop where
  label : ∀ i, s i = 1 ↔ γ i = true
  mate : ∀ i, ∃ k, k ≠ i ∧ root k = root i
  equal : ∀ i k, root i = root k → s i = s k

variable (o : Split h h' a b j) (u₀ : parts γ h a)
  (R : Registry γ h' b T D g) (S : T.Sound D s w root a p M)
include o u₀ R

theorem previous_wide (e : E) (m : a (T.anchor (T.names.extra e false)) = a j) :
    IndexStack.wide j (fiber a j) := by
  rw [R.anchor,o.own] at m
  obtain ⟨L,t,v,_⟩ := o.continues (R.valid e)
  rw [m] at t
  exact lift_wide v (t.hit (u₀ _ o.own)).1 t.sub j

include S
theorem simple_node (f : Matches γ s root) (z : ¬ IndexStack.wide j (fiber a j))
    (sig : s j = 1 ∨ s j = -1) : T.SimplePart root a s j := by
  have two : ∀ i k, a i = a j → a k = a j → i ≠ k → i = j ∨ k = j := by
    intro i k v l b
    by_cases e : i = j
    · exact .inl e
    exact .inr (by by_contra y;exact z ⟨i,k,v.trans o.own,l.trans o.own,e,y,b⟩)
  have mates : ∀ i, a i = a j → root i = root j := by
    obtain ⟨k,y,u⟩ := f.mate j
    intro i v
    by_cases e : i = k
    · exact e ▸ u
    rw [(two i k v (S.cover _ _ u) e).resolve_right y]
  exact ⟨fun e m => z (previous_wide o u₀ R e m),mates,two,
    fun i l => f.equal _ _ (mates i l),sig⟩

end

/-! When the row set does not change, the old cut still describes every ray of the merged component except possible original columns. -/
section
variable (o : Split h h' a b j) (u₀ : parts γ h a)
  (R : Registry γ h' b T D g) (S : T.Sound D s w root a p M)

section

include o u₀ R S

theorem fixed_child (f : Matches γ s root)
    (r : rows γ (fiber b j) = rows γ (fiber a j))
    (q : T.toFieldBook.fixedSite x) (t : a (T.anchor x) = j) : b (T.anchor x) = j := by
  have mem : ∀ i, a i = j → γ i = true → b i = j := by
    intro i m y
    exact (in_rows.mp (show i ∈ rows γ (fiber b j) by rw [r];exact in_rows.mpr ⟨m,y⟩)).1
  obtain ⟨i,rfl⟩ := T.names.surjective x
  rcases i with i|⟨e,c⟩
  · change a (T.anchor (T.names.first i)) = j at t
    change b (T.anchor (T.names.first i)) = j
    rw [S.original] at t ⊢
    rcases q with l|⟨e,c,m⟩
    · exact mem _ t ((f.label i).mp ((S.fits.realSide i).symm.trans l))
    simp [Names.extra] at m
  have e₁ : T.anchor (T.names.extra e c) = (g e).2 := by
    cases c
    · exact R.anchor e
    exact (S.pair e).symm.trans (R.anchor e)
  change a (T.anchor (T.names.extra e c)) = j at t
  change b (T.anchor (T.names.extra e c)) = j
  rw [e₁] at t ⊢
  obtain ⟨L,l,w,_⟩ := R.valid e
  obtain ⟨i,m,u⟩ := l.row (o.back u₀ _ (o.lower _)) w
  have y : b i = b (g e).2 := l.sub m
  exact y.symm.trans (mem i ((o.parent i).symm.trans
    ((congrArg a y).trans ((o.parent _).trans t))) u)

theorem pivot_ready (f : Matches γ s root) (q : marked γ h' b (token γ a j)) :
    ∃ e, g e = token γ a j ∧ T.Reusable D a j e := by
  obtain ⟨l,w,m⟩ := o.prior_key u₀ q
  obtain ⟨e,ge,v⟩ := R.current _ l w
  refine ⟨e,ge.trans m,v.top,v.central,?_⟩
  intro x t
  rw [v.sites _ t]
  change (b (T.anchor x) = b j ∧ _) ↔ (a (T.anchor x) = a j ∧ _)
  rw [l,o.own]
  exact and_congr_left' ⟨fun y => (o.parent _).symm.trans ((congrArg a y).trans o.own),
    fixed_child o u₀ R S f (congrArg Prod.fst m) t⟩

end

/-! The current key of every unaffected component stays at the same site and depth after a reset or reuse. -/
section

theorem Registry.install (u : Registry γ h a T D g) (C : Matrix (Fin n) (Fin n) F) :
    Registry γ h a (T.install C) D g :=
  ⟨u.unique,u.valid,u.all,u.anchor,fun k y w => by
    obtain ⟨e,m,v⟩ := u.current k y w
    exact ⟨e,m,v.top,v.central,v.sites⟩⟩

include o R
theorem neighbor (z : a k = k) (y : k ≠ j) (w : IndexStack.wide k (fiber a k)) :
    ∃ e, g e = token γ a k ∧ T.Reusable D a k e := by
  obtain ⟨m,l⟩ := o.other z y
  obtain ⟨e,t,q⟩ := R.current _ m (l.symm ▸ w)
  refine ⟨e,?_,q.top,q.central,?_⟩
  · simpa only [token,l] using t
  intro x f
  rw [q.sites _ f]
  change (b (T.anchor x) = b k ∧ _) ↔ (a (T.anchor x) = a k ∧ _)
  rw [m,z]
  exact and_congr_left' (show T.anchor x ∈ fiber b k ↔ T.anchor x ∈ fiber a k by rw [l])

include u₀
theorem register_reset (d : ℕ) (w : ¬ IndexStack.wide j (fiber a j)) :
    Registry γ h a (T.reset a j d) D g := by
  refine ⟨R.unique,fun e => o.continues (R.valid e),fun z l => R.all z
    ((o.one_new u₀ l).resolve_right (fun p => w p.2)),R.anchor,?_⟩
  intro k l v
  have y : k ≠ j := by rintro rfl; exact w v
  obtain ⟨e,m,q⟩ := neighbor o R l y v
  exact ⟨e,m,q.top,q.central,q.sites⟩

include S
theorem register_reuse (c : Fin n → F) (d : ℕ) (r : g e = token γ a j)
    (v : T.Reusable D a j e) :
    Registry γ h a (T.reuse j c e d) (D.move (T.span a j) d) g := by
  refine ⟨R.unique,fun e => o.continues (R.valid e),?_,R.anchor,?_⟩
  · intro z t
    rcases o.one_new u₀ t with f|⟨y,_⟩
    · exact R.all z f
    exact ⟨e,r.trans y.symm⟩
  intro k l w
  by_cases y : k = j
  · subst k
    exact ⟨e,r,v.again c d⟩
  obtain ⟨f,m,q⟩ := neighbor o R l y w
  refine ⟨f,m,q.top,?_,q.sites⟩
  change (D.move _ d).depth (T.port k) = 0
  have t : T.port k ∉ T.span a j := fun e => y (by
    have b := e.1
    rwa [S.center,l,o.own] at b)
  rw [Trail.depth_move,q.central,ite_eq_right t,add_zero]

end

/-! A new pair exposes exactly the chosen pivot. All other exposed pairs remain at their previous depth. -/
section

theorem created (T : Board F (Fin n) E V) (D : Trail V) (d : ℕ) :
    (T.build s p a j c d).Reusable (D.extend (T.piece a j) d) a j none := by
  refine ⟨promote_at _ _,?_,?_⟩
  · change (D.extend _ _).depth (promote T.port j j) = 0
    rw [promote_at,Trail.depth_head]
  rintro (_|(_|x)) _ <;>
    simp [Board.build,FieldBook.decorate,Cuts.extend,Board.span,Board.piece,oldAt,promote_at,Skew.cons]

include o S
theorem beside (d : ℕ) (l : a k = k) (y : k ≠ j) (v : T.Reusable D a k e) :
    (T.build s p a j c d).Reusable (D.extend (T.piece a j) d) a k (some e) := by
  have t : T.port k ∉ T.piece a j := by
    change a (T.anchor (T.port k)) ≠ a j
    rwa [S.center,l,o.own]
  refine ⟨?_,?_,?_⟩
  · change promote T.port j k = oldAt (T.names.extra e false)
    rw [promote_ne y,v.top]
  · change (D.extend _ _).depth (promote T.port j k) = 0
    rw [promote_ne y,Trail.depth_old,v.central,ite_eq_right t,add_zero]
  rintro (_|(_|x)) q
  · simp [Board.build,FieldBook.decorate,Cuts.extend,Board.span,oldAt,Skew.cons,o.own,l,Ne.symm y]
  · simp [Board.build,FieldBook.decorate,Cuts.extend,Board.span,oldAt,Skew.cons,o.own,l,Ne.symm y]
  have r : T.toFieldBook.fixedSite x := FieldBook.fixed_old
    (L:=T.piece a j) (u:=s j) (t:=p j) (m:=embed T.port (wiredPivot j c)) (d:=d) q
  simpa [Board.build,FieldBook.decorate,Cuts.extend,Board.span,oldAt,Skew.cons,promote_ne y]
    using v.sites x r

end

/-! Allocate one new address only on the first occurrence of a wide key. The new address map remains a bijection onto all marked keys. -/
section

include o u₀ R S

theorem register_new (c : Fin n → F) (d : ℕ) (w : IndexStack.wide j (fiber a j))
    (r : ¬ marked γ h' b (token γ a j)) :
    Registry γ h a (T.build s p a j c d) (D.extend (T.piece a j) d)
      (Skew.cons (token γ a j) g) := by
  have away (e : E) : g e ≠ token γ a j := fun t => r (t ▸ R.valid e)
  constructor
  · rintro (_|e) (_|f) l
    · rfl
    · exact (away _ l.symm).elim
    · exact (away _ l).elim
    exact congrArg some (R.unique l)
  · rintro (_|e)
    · exact marked_self o.own w
    exact o.continues (R.valid e)
  · intro z u
    rcases o.one_new u₀ u with m|⟨y,_⟩
    · obtain ⟨e,t⟩ := R.all z m
      exact ⟨some e,t⟩
    exact ⟨none,y.symm⟩
  · rintro (_|e)
    · rfl
    exact R.anchor e
  intro k l z
  by_cases y : k = j
  · subst k
    exact ⟨none,rfl,created _ _ _⟩
  obtain ⟨e,m,v⟩ := neighbor o R l y z
  exact ⟨some e,m,beside o S d l y v⟩

end

end

/-! A construction trace for the compressed matrix, retaining the original plates seen at every branching point. -/
section
open PlateUse

structure Frame (γ : Fin n → Bool) (root : Fin n → Fin n) (s p : Fin n → ℤ)
    (h : Fin n → Pile F) (a : Fin n → Fin n) (j : Fin n) (d : Plate F n)
    (P : FamilyOut F (Fin n)) (t : ℕ) (T : Board F (Fin n) E V) (D : Trail V)
    (g : E → Key n) : Prop where
  branch : Branch s p h a j d P t
  fixed : ∀ i, a (a i) = a i
  ord : parts γ h a
  old : Registry γ (previous a j d h) (pin a j d) T D g
  ok : ∃ w M, T.Sound D s w root (pin a j d) (earlier a j d p) M

def placed (T : Board F (Fin n) E V) (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) :=
  T.install (PlateUse.block a j d)

/-- Erased construction trace. It retains the actual values of each reconstruction operation
so readout formulas can be verified by induction without comparing proof witnesses. -/
inductive Evolution (F : Type) [Field F] (γ : Fin n → Bool)
    (root : Fin n → Fin n) (s : Fin n → ℤ) :
    (Fin n → Pile F) → (Fin n → Fin n) → (Fin n → ℤ) →
    {E V : Type} → [Fintype E] → [Fintype V] → [DecidableEq V] →
    Board F (Fin n) E V → Trail V → (E → Key n) → Prop where
  | base {h : Fin n → Pile F} {a : Fin n → Fin n} {p : Fin n → ℤ} (zero : ∀ i, (h i).2.1 = 0) (pair : ∀ i k, a i = a k → root i = root k) :
      Evolution F γ root s h a p (Board.initial F s p) (Trail.blank (Fin n)) Empty.elim
  | fresh {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] {h a p j d P t}
      {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
      (data : Frame γ root s p h a j d P t T D g)
      (prev : Evolution F γ root s (previous a j d h) (pin a j d) (earlier a j d p) T D g)
      (wide : IndexStack.wide j (fiber a j))
      (new : ¬ marked γ (previous a j d h) (pin a j d) (token γ a j)) :
      Evolution F γ root s h a p
        ((placed T a j d).build s (earlier a j d p) a j (scalar a j d) t)
        (D.extend (T.piece a j) t) (Skew.cons (token γ a j) g)
  | again {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] {h a p j d P t}
      {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n} {e : E}
      (data : Frame γ root s p h a j d P t T D g)
      (prev : Evolution F γ root s (previous a j d h) (pin a j d) (earlier a j d p) T D g)
      (label : g e = token γ a j) (reuse : T.Reusable D a j e) :
      Evolution F γ root s h a p
        ((placed T a j d).reuse j (scalar a j d) e t) (D.move (T.span a j) t) g
  | reset {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] {h a p j d P t}
      {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
      (data : Frame γ root s p h a j d P t T D g)
      (prev : Evolution F γ root s (previous a j d h) (pin a j d) (earlier a j d p) T D g)
      (tiny : ¬ IndexStack.wide j (fiber a j)) (simple : T.SimplePart root a s j) :
      Evolution F γ root s h a p ((placed T a j d).reset a j t) D g

end

end

end NR53.Phys.Bands
