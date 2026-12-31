import NR53.LevelQuote

/-! A reset only changes the exposed prices on its own two axes, both below their last wide ancestor. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {x : Cabinet F}
  {h h' : Fin n → Pile F} {i j k l : Fin n} {d e q b : ℕ}
  {σ τ : Fin n → ℕ} {a₀ a₁ root : Fin n → Fin n} {z : Key n}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n} {f r : E}
variable (p : Sound n x)

section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (a : Cached n x) (l₀ : Slice x σ h a₀) (w₀ : Billed x π h a₀)
variable (z₀ : Frame (row x n) root s π h a₀ j B P t T D g)
  (y : Quoted x (raised σ a₀ j) T s g)
include a l₀ w₀ z₀ y

theorem quote_reset (w : ¬ IndexStack.wide j (fiber a₀ j))
    (m : T.SimplePart root a₀ s j) :
    Quoted x σ ((placed T a₀ j B).reset a₀ j t) s g := by
  have o := opening z₀.fixed z₀.branch
  obtain ⟨_,_,b⟩ := z₀.ok
  refine ⟨?_,y.face,?_,?_⟩
  · intro i
    change T.resetFee a₀ j t (T.names.first i) = _
    rw [Board.resetFee,b.original,o.own,y.real,raised]
    by_cases r : a₀ i = j
    · have l := le_of_not_gt (mt (l₀.extends_iff p r).mp w)
      rw [ite_eq_left r,ite_eq_left r,max_eq_left l,max_eq_left (l.trans (Nat.le_succ _)),
        branch_price p a l₀ w₀ z₀ r]
      split_ifs <;> grind
    rw [ite_eq_right r,ite_eq_right r]
  · intro e
    change T.resetFee a₀ j t (T.names.extra e false) = _
    have l := m.pure e
    have u := l
    rw [z₀.old.anchor,o.own] at u
    rw [Board.resetFee,ite_eq_right l,y.high,raised,ite_eq_right u]
  intro e
  change T.resetFee a₀ j t (T.names.extra e true) = _
  rw [Board.resetFee,← b.pair,ite_eq_right (m.pure e),y.low]

end

/-! A newly allocated wire freezes its inner price at the bottom of its interval. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (a : Cached n x) (l₀ : Slice x σ h a₀) (w₀ : Billed x π h a₀)
variable (z₀ : Frame (row x n) root s π h a₀ j B P t T D g)
  (y : Quoted x (raised σ a₀ j) T s g)
include a l₀ w₀ z₀ y

theorem quote_new (w : IndexStack.wide j (fiber a₀ j))
    (q : ¬ marked (row x n) (previous a₀ j B h) (pin a₀ j B) (token (row x n) a₀ j)) :
    Quoted x σ ((placed T a₀ j B).build s (PlateUse.earlier a₀ j B π) a₀ j (PlateUse.scalar a₀ j B) t)
      s (Skew.cons (token (row x n) a₀ j) g) := by
  have o := opening z₀.fixed z₀.branch
  have l := l₀.pull p o
  have r := (w₀.step z₀.branch).read p a l j
  rw [raised,ite_eq_left o.own] at r
  have d := l₀.run o.own w
  have m : onset x (token (row x n) a₀ j) ≤ σ j :=
    (((named p d).interval p).mp d).1
  constructor
  · intro i
    rw [← advance_real p l₀ w]
    exact y.real i
  · rintro (_|e)
    · rfl
    exact y.face e
  · rintro (_|e)
    · change PlateUse.earlier a₀ j B π j + t = amount x j.val (max (σ j) (onset x (token (row x n) a₀ j)))
      rw [max_eq_left m,branch_price p a l₀ w₀ z₀ o.own,ite_eq_left rfl,r]
    have ne : g e ≠ token (row x n) a₀ j := fun m => q (m ▸ z₀.old.valid e)
    have b := y.high e
    rw [advance_old p l₀ o (z₀.old.valid e) ne] at b
    exact b
  rintro (_|e)
  · change -PlateUse.earlier a₀ j B π j = -amount x j.val (origin x (token (row x n) a₀ j))
    rw [advance_new p l₀ o w q,r]
  exact y.low e

end

/-! When extending a run, only the outward price of its pivot moves. All existing inward fees remain unchanged. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (a : Cached n x) (l₀ : Slice x σ h a₀) (w₀ : Billed x π h a₀)
variable (z₀ : Frame (row x n) root s π h a₀ j B P t T D g)
  (y : Quoted x (raised σ a₀ j) T s g)
include a l₀ w₀ z₀ y

theorem quote_again (q : g f = token (row x n) a₀ j) (v₀ : T.Reusable D a₀ j f) :
    Quoted x σ ((placed T a₀ j B).reuse j (PlateUse.scalar a₀ j B) f t) s g := by
  have o := opening z₀.fixed z₀.branch
  have h₀ := o.continues (z₀.old.valid f)
  rw [q] at h₀
  obtain ⟨L,u,m,_⟩ := h₀
  change Seen h (fiber a₀ (a₀ j)) (a₀ j) L j at u
  rw [o.own] at u
  have w := lift_wide m (u.hit (z₀.ord _ o.own)).1 u.sub j
  have d := l₀.run o.own w
  have b : onset x (token (row x n) a₀ j) ≤ σ j :=
    (((named p d).interval p).mp d).1
  refine ⟨?_,y.face,?_,?_⟩
  · intro i
    change T.extendFee j t (T.names.first i) = _
    rw [v₀.ordinary,y.real,advance_real p l₀ w]
  · intro e
    change T.extendFee j t (T.names.extra e false) = _
    rw [Board.extendFee,v₀.top,y.high]
    by_cases l : e = f
    · subst e
      rw [ite_eq_left rfl,q]
      change amount x j.val (max (raised σ a₀ j j) _) + _ = amount x j.val (max (σ j) _)
      rw [raised,ite_eq_left o.own,max_eq_left (b.trans (Nat.le_succ _)),max_eq_left b,
        branch_price p a l₀ w₀ z₀ o.own,ite_eq_left rfl]
    have ne := (z₀.old.unique.ne l).trans_eq q
    rw [advance_old p l₀ o (z₀.old.valid e) ne]
    simp [Names.extra,l]
  intro e
  change T.extendFee j t (T.names.extra e true) = _
  rw [Board.extendFee,v₀.top,y.low]
  simp [Names.extra]

end

/-! Price readout for the whole compressed physical board, with three scalar lookups per entry and no recursion in the decoder. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem quoted (a : Cached n x) (tr : Evolution F (row x n) root s h a₀ π T D g)
    (l : Slice x σ h a₀) (v : Registry (row x n) h a₀ T D g)
    (w : Billed x π h a₀) : Quoted x σ T s g := by
  induction tr generalizing σ with
  | base => exact quote_base p a l w v
  | fresh t _ b q ih =>
    exact quote_new p a l w t
      (ih (l.pull p (opening t.fixed t.branch)) t.old (w.step t.branch)) b q
  | again t _ b q ih =>
    exact quote_again p a l w t
      (ih (l.pull p (opening t.fixed t.branch)) t.old (w.step t.branch)) b q
  | reset t _ b q ih =>
    exact quote_reset p a l w t
      (ih (l.pull p (opening t.fixed t.branch)) t.old (w.step t.branch)) b q

end

/-! Boundary queries identify the active component and the meeting of two axes, both before and after a split. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem symmetric (i k : Fin n) : boundary x i.val k.val = boundary x k.val i.val := by
  have y (i k : Fin n) : boundary x i.val k.val ≤ boundary x k.val i.val := by
    by_contra! h
    obtain ⟨l,a,b⟩ := (common_iff p.own p.order).mpr h
    exact lt_irrefl _ ((common_iff p.own p.order).mp ⟨l,b,a⟩)
  exact le_antisymm (y _ _) (y _ _)

variable (l₀ : Slice x σ h a₀)
include l₀
theorem Slice.common_iff (i k : Fin n) :
    σ i < boundary x i.val k.val ↔ a₀ i = a₀ k := by
  rw [← cell_iff p.own p.order (l₀.at_site p i),← l₀.group]
  exact eq_comm

theorem Slice.inside (i k : Fin n) (b : a₀ i = j) (y : a₀ j = j) :
    σ j + 1 ≤ boundary x i.val k.val ↔ a₀ k = j := by
  rw [← l₀.uniform _ _ (b.trans y.symm),Nat.succ_le_iff,l₀.common_iff p,b,eq_comm]

theorem Slice.meets (o : Split h h' a₀ a₁ j) (b : a₀ i = j) (q : a₀ k = j) :
    boundary x i.val k.val = σ i+1 ↔ a₁ i ≠ a₁ k := by
  have y := (l₀.common_iff p i k).mpr (b.trans q.symm)
  have f := (l₀.pull p o).common_iff p i k
  rw [raised,ite_eq_left b] at f
  rw [ne_eq,← f]
  omega

end

/-! Criteria for the positions of all real and auxiliary coordinates in compressed cuts. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

structure Routed (x : Cabinet F) (T : Board F (Fin n) E V) (g : E → Key n) : Prop where
  real : ∀ e i, T.names.first i ∈ T.cuts.part e ↔
    origin x (g e) ≤ boundary x (g e).2.val i.val
  own : ∀ e b, T.names.extra e b ∈ T.cuts.part e ↔ b = true
  other : ∀ e f, f ≠ e → ∀ b, T.names.extra f b ∈ T.cuts.part e ↔
    origin x (g e) ≤ boundary x (g e).2.val (g f).2.val ∧ origin x (g e) < origin x (g f)

variable (l₀ : Slice x σ h a₀) (o₀ : Split h h' a₀ a₁ j)
include l₀ o₀

theorem first_above (w : marked (row x n) h' a₁ z) (e : a₀ z.2 = j) :
    σ j + 1 < origin x z := by
  have b := l₀.pull p o₀
  have v := ((slot_under p b w).remaining p b).mp w
  rw [raised,ite_eq_left e,l₀.uniform _ _ (e.trans o₀.own.symm)] at v
  exact v

theorem cannot_cover (w : marked (row x n) h' a₁ z) :
    ¬(origin x z ≤ boundary x z.2.val j.val ∧ origin x z < σ j+1) := by
  rintro ⟨a,b⟩
  have u := o₀.continues w
  have v : σ z.2 < origin x z := ((slot_under p l₀ u).remaining p l₀).mp u
  have e := ((l₀.common_iff p _ _).mp (v.trans_le a)).trans o₀.own
  exact (first_above p l₀ o₀ w e).asymm b

end

/-! The creation of a compressed edge fixes its cut once. Its membership can be tested via the original boundary and two creation depths. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem route_new (l : Slice x σ h a₀)
    (v : Frame (row x n) root s π h a₀ j B P t T D g) (u₀ : Routed x T g)
    (w : IndexStack.wide j (fiber a₀ j))
    (q : ¬ marked (row x n) (previous a₀ j B h) (pin a₀ j B) (token (row x n) a₀ j)) :
    Routed x ((placed T a₀ j B).build s (PlateUse.earlier a₀ j B π) a₀ j (PlateUse.scalar a₀ j B) t)
      (Skew.cons (token (row x n) a₀ j) g) := by
  have o := opening v.fixed v.branch
  have m := advance_new p l o w q
  obtain ⟨_,_,b⟩ := v.ok
  let G := T.cuts.extend (T.piece a₀ j) t
  have enter (u : V) :
      oldAt u ∈ G.part none ↔ origin x (token (row x n) a₀ j) ≤
        boundary x j.val (T.anchor u).val := by
    rw [m,l.inside p _ _ o.own o.own]
    simp [G,Cuts.extend,Board.piece,oldAt,o.own]
  have keep (f : E) (u : V) : oldAt u ∈ G.part (some f) ↔ u ∈ T.cuts.part f := by
    simp [G,Cuts.extend,oldAt]
  constructor
  · rintro (_|e) i
    · have y := enter (T.names.first i)
      rw [b.original] at y
      exact y
    exact (keep e (T.names.first i)).trans (u₀.real e i)
  · rintro (_|e) y
    · cases y
      · change (none : Extended V) ∈ G.part none ↔ false = true
        simp [G,Cuts.extend,oldAt]
      change some none ∈ G.part none ↔ true = true
      simp [G,Cuts.extend]
    exact (keep e _).trans (u₀.own e y)
  rintro (_|e) (_|f) h d
  · exact (h rfl).elim
  · have a : T.anchor (T.names.extra f d) = (g f).2 := by
      cases d
      · exact v.old.anchor f
      exact (b.pair f).symm.trans (v.old.anchor f)
    have y := enter (T.names.extra f d)
    rw [a,m,l.inside p _ _ o.own o.own] at y
    change oldAt (T.names.extra f d) ∈ G.part none ↔
      origin x (token (row x n) a₀ j) ≤ boundary x j.val (g f).2.val ∧
      origin x (token (row x n) a₀ j) < origin x (g f)
    rw [m,l.inside p _ _ o.own o.own,y]
    exact ⟨fun e => ⟨e,first_above p l o (v.old.valid f) e⟩,And.left⟩
  · have y := cannot_cover p l o (v.old.valid e)
    rw [← m] at y
    apply iff_of_false _ y
    cases d
    · change (none : Extended V) ∉ G.part (some e)
      simp [G,Cuts.extend,oldAt]
    change some none ∉ G.part (some e)
    simp [G,Cuts.extend,oldAt]
  exact (keep e _).trans (u₀.other e f (fun z => h (congrArg some z)) d)

end

/-! The cut membership of every endpoint is determined by its address and the two original pile labels. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem routed (tr : Evolution F (row x n) root s h a₀ π T D g)
    (l : Slice x σ h a₀) : Routed x T g := by
  induction tr generalizing σ with
  | base => exact ⟨fun e => Empty.elim e,fun e => Empty.elim e,fun e => Empty.elim e⟩
  | fresh t _ b q ih =>
    exact route_new p l t (ih (l.pull p (opening t.fixed t.branch))) b q
  | again t _ _ _ ih | reset t _ _ _ ih =>
    have a := ih (l.pull p (opening t.fixed t.branch))
    exact ⟨a.real,a.own,a.other⟩

end

/-! The port of an axis cannot change in an interval containing no creation at that axis. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem occurs.common (a : occurs x z d) (q : d < boundary x z.2.val i.val) :
    i ∈ cell x d z.2 := (cell_iff p.own p.order (a.pin p)).mpr q

theorem occurs.avoid (a : occurs x z d) (q : d < boundary x z.2.val i.val)
    (r : Slot x z (codeFor x z)) (y : newAt x i.val d) :
    i = z.2 ∧ origin x z = d+1 := by
  obtain ⟨k,l,b,c⟩ := y
  obtain ⟨w,v⟩ := to_key p _ l
  rw [v.name p,Fin.val_inj] at b
  have m := v.last p
  rw [c,Nat.add_sub_cancel] at m
  have g := a.common p q
  have f := m.pin p
  rw [b] at f
  have o := r.agree_at p v a m g (by rwa [b])
  have t := (separate g (show i ∈ cell x d w.2 by rwa [b])).trans b
  exact ⟨t.symm,by rw [origin,o,c]⟩

theorem Born.detect (u : Born x i t) (l : e ≤ depth x i.val+1) (v : t ≤ e) :
    newAt x i.val (t-1) ∧ 0 < t := by
  rcases u with u|⟨w,r,g,rfl⟩
  · omega
  have h : 0 < origin x w := Nat.zero_lt_of_lt (r.nonempty p)
  exact ⟨⟨_,r.1,(r.name p).trans (congrArg _ g), (Nat.sub_add_cancel h).symm⟩,h⟩

theorem unchanged_port (u : Born x i t) (g : d < t) (l : d ≤ e)
    (m : e ≤ depth x i.val+1)
    (w : ∀ a, d ≤ a → a < e → ¬ newAt x i.val a) :
    visible x i.val t d ↔ visible x i.val t e := by
  have k : e < t := by
    by_contra! y
    obtain ⟨r,a⟩ := u.detect p m y
    exact w _ (by omega) (by omega) r
  induction e, l using Nat.le_induction with
  | base => rfl
  | succ e h ih =>
    have a : visible x i.val t d ↔ visible x i.val t e :=
      ih (by omega) (fun a r y => w _ r (by omega)) (by omega)
    exact a.trans ((visible_step (x:=x) (i:=i) k).trans (and_iff_left (w _ h (by omega))))

end

/-! All pre-existing nonpivot axes retain their endpoint throughout the portion of a reused run in which they participate. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

def point (x : Cabinet F) (z : Key n) (i : Fin n) :=
  min (origin x z) (boundary x z.2.val i.val)

theorem bound_contact (i j : Fin n) : boundary x i.val j.val ≤ depth x j.val+1 := by
  by_contra! y
  obtain ⟨k,_,u⟩ := (common_iff p.own p.order).mpr y
  exact Nat.not_succ_le_self _ u.1

theorem stable_to (a : occurs x z d) (m : d ≤ e) (l : e ≤ point x z i)
    (v : e < origin x z ∨ i ≠ z.2) (u : Born x i t) (g : d < t) :
    visible x i.val t d ↔ visible x i.val t e := by
  rw [point,le_min_iff] at l
  have r := named p a
  refine unchanged_port p u g m (l.2.trans (bound_contact p _ _)) ?_
  intro b k y w
  have r₀ := ((r.interval p).mp a).1
  have c := (r.interval p).mpr ⟨r₀.trans k,y.trans_le l.1⟩
  obtain ⟨q,f⟩ := c.avoid p (y.trans_le l.2) r w
  rcases v with h|h
  · omega
  exact h q

theorem stable_next (a : occurs x z d) (m : d+1 ≤ e) (l : e ≤ point x z i)
    (v : e < origin x z ∨ i ≠ z.2) (u : Born x i t) (g : d+1 < t) :
    visible x i.val t (d+1) ↔ visible x i.val t e := by
  rcases m.eq_or_lt with eq|h
  · rw [eq]
  have r := named p a
  have b := (le_min_iff.mp l).1
  have c := (r.interval p).mpr ⟨((r.interval p).mp a).1.trans (Nat.le_succ _),h.trans_le b⟩
  exact stable_to p c m l v u g

end

/-! Read one original contact and one pivot adjustment by taking differences of cumulative fields. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

def reading (x : Cabinet F) (i k b : ℕ) :=
  if b = 0 then edge x.1.1.1.1 i k
  else edge ((x.2 i).2.2 (depth x i-b)).2.2.2.1 i k

omit p in
theorem fund_zero (x : Cabinet F) (i d : ℕ) : fund x i d d = 0 := sub_self _

omit p in
theorem fund_add (x : Cabinet F) (i a b c : ℕ) :
    fund x i a c = fund x i a b + fund x i b c := by
  unfold fund
  ring

variable (l₀ : Slice x σ h a₀) (z₀ : Branch s π h a₀ j B P t)
include l₀ z₀

omit p in
theorem fund_step (a : Cached n x) (y : a₀ i = j) :
    fund x i.val (σ i) (σ i+1) = PlateUse.scalar a₀ j B i := by
  have v := l₀.pile i
  have u := z₀.points.exists_at i y
  rw [fund,subtotal,subtotal,Pile.slice_agrees,Pile.slice_agrees]
  change (past x (σ i) i).factor - (past x (σ i+1) i).factor = _
  rw [past_lower,lower,← v.factor_eq,← (v.prev u).factor_eq,(a.sliced l₀ i).factor_pop u,
    z₀.points.coeff _ y,PlateUse.scalar,replacePart,ite_eq_left y]
  ring

omit p in
theorem reading_step (y : a₀ i = j) (m : a₀ k = j) :
    reading x i.val k.val (σ i+1) = B.K i k := by
  have t := z₀.points.entry _ y _ m
  rw [(l₀.pile i).last (z₀.points.exists_at i y),Pile.top,Pile.datum,past_data,past_depth,
    Nat.sub_sub] at t
  exact t

end

end NR53.Phys.Bands.Level
