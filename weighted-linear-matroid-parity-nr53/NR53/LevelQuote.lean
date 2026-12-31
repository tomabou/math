import NR53.LevelExtent
import NR53.TrailKey

/-! An outward endpoint ceases to be a port when the next distinct run of its pivot is mounted. The threshold is found by one scalar scan. -/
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

def delay (y : Index) (i t : ℕ) :=
  scan 0 fun q a =>
    let r := y.2 q
    if r.2.2.2 = i ∧ r.2.2.1 < t then max a r.2.2.1 else a

def lag (y : Index) (i t : ℕ) := delay y i t y.1

omit p in
theorem delay_le (y : Index) (i t d b : ℕ) :
    delay y i t b ≤ d ↔ ∀ q, q < b → (y.2 q).2.2.2 = i → (y.2 q).2.2.1 < t →
      (y.2 q).2.2.1 ≤ d := by
  induction b with
  | zero => simp [delay,scan]
  | succ b ih =>
    change (if (y.2 b).2.2.2 = i ∧ (y.2 b).2.2.1 < t then
      max (delay y i t b) (y.2 b).2.2.1 else delay y i t b) ≤ d ↔ _
    have y : (∀ q, q < b+1 → (y.2 q).2.2.2 = i →
        (y.2 q).2.2.1 < t → (y.2 q).2.2.1 ≤ d) ↔
        delay y i t b ≤ d ∧ ((y.2 b).2.2.2 = i → (y.2 b).2.2.1 < t → (y.2 b).2.2.1 ≤ d) := by
      rw [ih]
      constructor
      · exact fun v => ⟨fun q h => v q (by omega),v b (by omega)⟩
      rintro ⟨l,r⟩ q m
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|s
      · exact r
      exact l _ s
    rw [y]
    split
    · rw [max_le_iff];tauto
    · tauto

omit p in
theorem lag_le (i t d : ℕ) :
    lag (directory x) i t ≤ d ↔ ∀ q, q < (directory x).1 → pivotOf x q = i →
      endAt x q < t → endAt x q ≤ d := delay_le _ _ _ _ _

theorem Slot.disjoint {w : Key n} (u : Slot x z q) (v : Slot x w b)
    (a : z.2 = w.2) (m : q ≠ b) :
    endAt x q ≤ beginAt x b ∨ endAt x b ≤ beginAt x q := by
  by_contra! r
  let d := max (beginAt x q) (beginAt x b)
  have e := u.nonempty p
  have f := v.nonempty p
  have l := (u.interval p (d:=d)).mpr ⟨le_max_left _ _,max_lt e r.1⟩
  have h := (v.interval p (d:=d)).mpr ⟨le_max_right _ _,max_lt r.2 f⟩
  exact m (u.agree_at p v l h (l.pin p) (by rw [a];exact h.pin p))

end

/-! Visibility intervals specify exactly when an old endpoint is still exposed at a working depth. -/
section

include p

def visible (x : Cabinet F) (i t d : ℕ) :=
  lag (directory x) i t ≤ d ∧ d < t

theorem Slot.covers (u : Slot x z q) (a : occurs x z d) :
    visible x z.2.val (endAt x q) d := by
  obtain ⟨b,l⟩ := (u.interval p).mp a
  refine ⟨(lag_le ..).mpr ?_,l⟩
  intro r g h t
  obtain ⟨w,v⟩ := to_key p _ g
  rw [v.name p,Fin.val_inj] at h
  have y := v.disjoint p u h (by rintro rfl;omega)
  have := v.nonempty p
  omega

omit p in
theorem visible_step {t : ℕ} (m : d+1 < t) :
    visible x i.val t d ↔ visible x i.val t (d+1) ∧
      ¬ ∃ q, q < (directory x).1 ∧ pivotOf x q = i.val ∧ endAt x q = d+1 := by
  simp only [visible,lag_le,and_iff_left m,and_iff_left (Nat.lt_of_succ_lt m)]
  constructor
  · intro v
    refine ⟨fun q u a e => (v _ u a e).trans (Nat.le_succ _),?_⟩
    rintro ⟨q,l,r,s⟩
    have := v q l r (s.trans_lt m)
    omega
  rintro ⟨v,w⟩ q l r s
  exact Nat.le_of_lt_succ (lt_of_le_of_ne (v _ l r s) (fun y => w ⟨q,l,r,y⟩))

omit p in
theorem Slice.run (t : Slice x σ h a₀) (m : a₀ j = j) (w : IndexStack.wide j (fiber a₀ j)) :
    occurs x (token (row x n) a₀ j) (σ j) := by
  have l := t.group j
  rw [m] at l
  exact ⟨l ▸ w,congrArg (rows (row x n)) l⟩

end

/-! Exactly one endpoint can be retired at a time, and this happens precisely in the allocation case of the physical reconstruction. -/
section

include p
variable (u : Slice x σ h a₀) (o : Split h h' a₀ a₁ j)
include u o

def newAt (x : Cabinet F) (i d : ℕ) :=
  ∃ q, q < (directory x).1 ∧ pivotOf x q = i ∧ endAt x q = d+1

theorem Slice.mounted (m : a₀ i = j) :
    newAt x i.val (σ i) ↔ i = j ∧ IndexStack.wide j (fiber a₀ j) ∧
      ¬ marked (row x n) h' a₁ (token (row x n) a₀ j) := by
  constructor
  · rintro ⟨q,b,y,v⟩
    obtain ⟨z,l⟩ := to_key p _ b
    rw [l.name p,Fin.val_inj] at y
    have r := l.last p
    rw [v,Nat.add_sub_cancel] at r
    have e := separate (u.at_site p i) (show i ∈ cell x (σ i) z.2 by
      have t := r.pin p
      rw [y] at t ⊢
      exact t)
    have a : i = j := y.symm.trans (e.symm.trans m)
    rw [a] at m y v r ⊢
    have b := u.group j
    rw [m] at b
    have z₀ : z = token (row x n) a₀ j := by
      refine Prod.ext ?_ y
      change _ = rows _ (fiber a₀ j)
      rw [r.2,y,b]
    have c := (l.remaining p (u.pull p o))
    rw [show raised σ a₀ j z.2 = σ j + 1 from by simp [raised,y,m],v,z₀] at c
    refine ⟨rfl,?_,mt c.mp (lt_irrefl _)⟩
    have t := r.1
    rwa [y,← b] at t
  rintro ⟨rfl,w,e⟩
  obtain ⟨q,a,_,l⟩ := to_slot p (u.run m w)
  rw [a.remaining p (u.pull p o)] at e
  simp only [token,raised,m,ite_true] at e
  exact ⟨q,a.1,a.name p,by omega⟩

end

/-! Represent outward physical coordinates by an axis and the end of the run that created the coordinate. Real axes use a sentinel past all possible runs. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

def onset (x : Cabinet F) (z : Key n) := beginAt x (codeFor x z)
def origin (x : Cabinet F) (z : Key n) := endAt x (codeFor x z)

def Born (x : Cabinet F) (i : Fin n) (t : ℕ) :=
  t = depth x i.val + 2 ∨ ∃ z : Key n, Slot x z (codeFor x z) ∧ z.2 = i ∧ t = origin x z

inductive Out (x : Cabinet F) (T : Board F (Fin n) E V) (g : E → Key n) :
    Fin n → ℕ → V → Prop where
  | real (i : Fin n) : Out x T g i (depth x i.val+2) (T.names.first i)
  | tip (e : E) : Out x T g (g e).2 (origin x (g e)) (T.names.extra e false)

theorem Out.present (l : Slice x σ h a₀)
    (r₀ : Registry (row x n) h a₀ T D g) (a : Out x T g i t u) :
    Born x i t ∧ σ i < t := by
  cases a with
  | real i => exact ⟨Or.inl rfl,(l.depth i).trans_lt (by omega)⟩
  | tip e =>
    have b := slot_under p l (r₀.valid e)
    exact ⟨.inr ⟨_,b,rfl,rfl⟩,(b.remaining p l).mp (r₀.valid e)⟩

omit p in
theorem Out.base (r₀ : Registry (row x n) h a₀ T D g) (S : T.Sound D s w root a₀ π M)
    (a : Out x T g i t u) : T.anchor u = i := by
  cases a with
  | real i => exact S.original _
  | tip e => exact r₀.anchor _

omit p in
theorem Out.earlier (a : Out x (placed T a₀ j B) g i t u) : Out x T g i t u := by
  cases a
  · exact .real _
  exact .tip _

omit p in
theorem Out.before_reuse (a : Out x ((placed T a₀ j B).reuse j c f m) g i t u) :
    Out x T g i t u := by
  cases a
  · exact .real _
  exact .tip _

omit p in
theorem Out.before_reset (a : Out x ((placed T a₀ j B).reset a₀ j m) g i t u) :
    Out x T g i t u := by
  cases a
  · exact .real _
  exact .tip _

omit p in
theorem Out.before_new {y : Extended V}
    (a : Out x ((placed T a₀ j B).build s π a₀ j c m)
      (Skew.cons (token (row x n) a₀ j) g) i t y) :
    (∃ u, Out x T g i t u ∧ y = oldAt u) ∨
      i = j ∧ t = origin x (token (row x n) a₀ j) ∧ y = none := by
  cases a with
  | real i => exact .inl ⟨_,.real _,rfl⟩
  | tip e =>
    cases e with
    | none => exact .inr ⟨rfl,rfl,rfl⟩
    | some e => exact .inl ⟨_,.tip e,rfl⟩

end

/-! A scalar visibility test evolves by exactly the same rule as promotion of an exposed endpoint. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

def Ports (x : Cabinet F) (σ : Fin n → ℕ) (T : Board F (Fin n) E V) (g : E → Key n) :=
  ∀ ⦃i m y⦄, Out x T g i m y → (y = T.port i ↔ visible x i.val m (σ i))

theorem ports_base (l : Slice x σ h a₀)
    (u₀ : Registry (row x n) h a₀ (Board.initial F s π) (Trail.blank _) Empty.elim) :
    Ports x σ (Board.initial F s π) Empty.elim := by
  intro i t v b
  cases b with
  | tip e => exact Empty.elim e
  | real i =>
    refine ⟨fun _ => ⟨(lag_le ..).mpr ?_,(l.depth i).trans_lt (by omega)⟩,fun _ => rfl⟩
    intro q a t e
    obtain ⟨z,w⟩ := to_key p q a
    rw [w.name p,Fin.val_inj] at t
    by_contra! m
    obtain ⟨o,_⟩ := u₀.all z ((w.remaining p l).mpr (by rwa [t]))
    exact Empty.elim o

variable (l₀ : Slice x σ h a₀) (o₀ : Split h h' a₀ a₁ j)
include l₀ o₀

theorem shift_visible (l : raised σ a₀ j i < t) :
    visible x i.val t (σ i) ↔ visible x i.val t (raised σ a₀ j i) ∧
      ¬(i = j ∧ IndexStack.wide j (fiber a₀ j) ∧
        ¬ marked (row x n) h' a₁ (token (row x n) a₀ j)) := by
  by_cases m : a₀ i = j
  · rw [raised,ite_eq_left m] at l ⊢
    rw [visible_step l,← l₀.mounted p o₀ m]
    rfl
  have r : i ≠ j := fun e => m (e ▸ o₀.own)
  simp [raised,m,r]

end

/-! The directory test finds the physical port for every axis at every intermediate return of the branch reconstruction. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem ports (tr : Evolution F (row x n) root s h a₀ π T D g)
    (l : Slice x σ h a₀) (v : Registry (row x n) h a₀ T D g) : Ports x σ T g := by
  induction tr generalizing σ with
  | base => exact ports_base p l v
  | @fresh E V _ _ _ h a π j B P t T D g data prev w new ih =>
    have o := opening data.fixed data.branch
    have z := l.pull p o
    intro i m y b
    rcases b.before_new with ⟨u,q,rfl⟩|⟨rfl,rfl,rfl⟩
    · have r := (q.present p z data.old).2
      rw [shift_visible p l o r,← ih z data.old q]
      change oldAt u = promote T.port j i ↔ _
      by_cases k : i = j
      · simp [k,promote_at,oldAt,w,new]
      simp [promote_ne k,oldAt,k]
    have b := l.run o.own w
    exact ⟨fun _ => (named p b).covers p b,fun _ => (promote_at _ _).symm⟩
  | @again E V _ _ _ h a π j B P t T D g e data prev q v ih =>
    have o := opening data.fixed data.branch
    have z := l.pull p o
    have w := data.old.valid e
    rw [q] at w
    intro i m y b
    have a := b.before_reuse
    rw [shift_visible p l o (a.present p z data.old).2,← ih z data.old a]
    simp only [w,not_true_eq_false,and_false,not_false_eq_true,and_true]
    rfl
  | reset data _ w _ ih =>
    have o := opening data.fixed data.branch
    have z := l.pull p o
    intro i m y b
    have a := b.before_reset
    rw [shift_visible p l o (a.present p z data.old).2,← ih z data.old a]
    simp only [w,false_and,and_false,not_false_eq_true,and_true]
    rfl

end

/-! Prices at arbitrary exposed depths are differences of signed prefix amounts. This holds in the original cabinet, independently of the order of opening. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

def Cached (n : ℕ) (x : Cabinet F) := ∀ i : Fin n, Pile.Sums i.val (x.2 i.val)

def amount (x : Cabinet F) (i d : ℕ) :=
  let h := x.2 i
  h.cash i (label x i 0) (x.1.1.1.2 i) -
    (h.sliceAt d).cash i (label x i d) 0

def subtotal (x : Cabinet F) (i d : ℕ) :=
  ((x.2 i).sliceAt d).factor

def fund (x : Cabinet F) (i s d : ℕ) := subtotal x i s - subtotal x i d

omit p in
theorem Cached.sliced (v : Cached n x) (b : Slice x σ h a₀) (i : Fin n) :
    Pile.Sums i.val (h i) := by
  have g := (v i).slice (σ i)
  rw [Pile.slice_agrees] at g
  exact g.same (reverse_same (b.pile _))

def Billed (x : Cabinet F) (π : Fin n → ℤ) (h : Fin n → Pile F)
    (a : Fin n → Fin n) := startPrices h a π = leafPrice n x

omit p in
theorem Billed.step (w : Billed x π h a₀) (z₀ : Branch s π h a₀ j B P t) :
    Billed x (PlateUse.earlier a₀ j B π) (previous a₀ j B h) (pin a₀ j B) := z₀.unchanged.trans w

theorem Billed.read (v : Cached n x) (b : Slice x σ h a₀) (w : Billed x π h a₀)
    (i : Fin n) : amount x i.val (σ i) = π i := by
  have r := congrFun w i
  have u : label x i.val 0 = (currentPin n x i).val := p.own i
  have f : label x i.val (σ i) = (a₀ i).val := (b.at_site p i).2
  have y := (v i).slice (σ i)
  rw [amount,u,f,(v i).cash_eq,y.cash_eq,Pile.slice_agrees]
  change leafPrice n x i - originalPrice i (a₀ i) 0 (past x (σ i) i) = _
  rw [← r,← original_eq i _ _ (b.pile i)]
  simp only [startPrices,originalPrice]
  ring

end

/-! Only the current wide run or a reset at a single original pair can change its corresponding stored endpoint price. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (l₀ : Slice x σ h a₀) (o₀ : Split h h' a₀ a₁ j)
include l₀

theorem Slice.extends_iff (m : a₀ i = j) :
    σ i < extent x i.val ↔ IndexStack.wide j (fiber a₀ j) := by
  rw [extent_iff p,l₀.big p,m]

theorem Slice.found_iff (r : marked (row x n) h a₀ z) (m : a₀ z.2 = j) :
    onset x z ≤ σ z.2 ↔
    z = token (row x n) a₀ j ∧ IndexStack.wide j (fiber a₀ j) := by
  have t := slot_under p l₀ r
  have l := (t.remaining p l₀).mp r
  have y := t.interval p (d:=σ z.2)
  rw [and_iff_left l] at y
  rw [onset,← y]
  constructor
  · intro f
    have u := separate (l₀.at_site p z.2) (f.pin p)
    have g := l₀.group z.2
    rw [u] at g
    rw [← m,u]
    exact ⟨Prod.ext (by rw [f.2];exact congrArg (rows (row x n)) g.symm) rfl,
      by rw [g];exact f.1⟩
  rintro ⟨rfl,w⟩
  exact l₀.run m w

include o₀

theorem advance_old (r : marked (row x n) h' a₁ z)
    (ne : z ≠ token (row x n) a₀ j) :
    max (raised σ a₀ j z.2) (onset x z) = max (σ z.2) (onset x z) := by
  rw [raised]
  split
  next m =>
    have q : ¬ onset x z ≤ σ z.2 := fun b =>
      ne (((l₀.found_iff p (o₀.continues r) m).mp b).1)
    omega
  rfl

omit o₀ in
theorem advance_real (w : IndexStack.wide j (fiber a₀ j)) (i : Fin n) :
    max (raised σ a₀ j i) (extent x i.val) = max (σ i) (extent x i.val) := by
  rw [raised]
  split
  next m =>
    have q := (l₀.extends_iff p m).mpr w
    omega
  rfl

theorem advance_new (w : IndexStack.wide j (fiber a₀ j))
    (e : ¬ marked (row x n) h' a₁ (token (row x n) a₀ j)) :
    origin x (token (row x n) a₀ j) = σ j + 1 := by
  have v := l₀.run o₀.own w
  have t := named p v
  have l := ((t.interval p).mp v).2
  rw [t.remaining p (l₀.pull p o₀)] at e
  change ¬raised σ a₀ j j < _ at e
  rw [raised,ite_eq_left o₀.own] at e
  unfold origin
  omega

end

/-! Each vertex has a price at one specific depth. Establish the formula before any indices have been allocated and relate prices on both sides of a frame. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

structure Quoted (x : Cabinet F) (σ : Fin n → ℕ) (T : Board F (Fin n) E V)
    (s : Fin n → ℤ) (g : E → Key n) : Prop where
  real : ∀ i, T.fee (T.names.first i) = amount x i.val (max (σ i) (extent x i.val))
  face : ∀ e, T.side (T.names.extra e false) = s (g e).2
  high : ∀ e, T.fee (T.names.extra e false) =
    amount x (g e).2.val (max (σ (g e).2) (onset x (g e)))
  low : ∀ e, T.fee (T.names.extra e true) = -amount x (g e).2.val (origin x (g e))

variable (a : Cached n x) (l₀ : Slice x σ h a₀) (w₀ : Billed x π h a₀)
include a l₀ w₀

theorem quote_base (v : Registry (row x n) h a₀ (Board.initial F s π)
    (Trail.blank _) Empty.elim) : Quoted x σ (Board.initial F s π) s Empty.elim := by
  refine ⟨?_,fun e => Empty.elim e,fun e => Empty.elim e,fun e => Empty.elim e⟩
  intro i
  have m : extent x i.val ≤ σ i := by
    by_contra! y
    have b := (l₀.extends_iff p (i:=i) rfl).mp y
    obtain ⟨e,_⟩ := v.all _ (marked_self (l₀.own p i) b)
    exact Empty.elim e
  rw [max_eq_left m,w₀.read p a l₀]
  rfl

variable (z₀ : Frame (row x n) root s π h a₀ j B P t T D g)
  (y : Quoted x (raised σ a₀ j) T s g)
include z₀

theorem branch_price (b : a₀ i = j) :
    amount x i.val (σ i) = if j = i then amount x i.val (σ i+1) + t
      else amount x i.val (σ i+1) - t := by
  have l := l₀.pull p (opening z₀.fixed z₀.branch)
  have r := (w₀.step z₀.branch).read p a l i
  rw [raised,ite_eq_left b,PlateUse.earlier,replacePart,ite_eq_left b] at r
  rw [w₀.read p a l₀,z₀.branch.price i b,r,stretch]

end

end NR53.Phys.Bands.Level
