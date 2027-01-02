import NR53.LevelField

/-! The inward ends never function as ports. A plug reads a given scalar only on the exposed outward end. -/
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

section
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

def Inset (T : Board F (Fin n) E V) :=
  ∀ e i, T.names.extra e true ≠ T.port i

theorem inset (tr : Evolution F (row x n) root s h a₀ π T D g) : Inset T := by
  induction tr with
  | base => exact fun e => Empty.elim e
  | @fresh E V _ _ _ h a π j B P t T D g data prev w new ih =>
    rintro (_|e) i
    · change (some none : Extended V) ≠ promote T.port j i
      by_cases d : i = j
      · rw [d,promote_at];simp
      simp [promote_ne d,oldAt]
    change oldAt (T.names.extra e true) ≠ promote T.port j i
    exact fun v => ih e i (promote_old.mp v).2
  | again _ _ _ _ ih | reset _ _ _ _ ih => exact ih

theorem Inset.place (y : Inset T) (a : Fin n → Fin n) (j : Fin n) (b : Plate F n) (e : E)
    (u : V) : (placed T a j b).mat (T.names.extra e true) u = T.mat (T.names.extra e true) u := by
  change T.mat _ u + plug T.port (PlateUse.block a j b) (T.names.extra e true) u = _
  rw [plug_left (y e),add_zero]

variable (v₀ : Ports x σ T g) (r₀ : Registry (row x n) h a₀ T D g)
  (S : T.Sound D s w root a₀ π M)
include v₀ r₀ S

theorem Out.absent (a : Out x T g i t u) (q : ¬ visible x i.val t (σ i)) :
    ∀ l, u ≠ T.port l := by
  intro l y
  have r := a.base r₀ S
  rw [y,S.center] at r
  exact q ((v₀ a).mp (r ▸ y))

theorem Out.embed (a : Out x T g i t u) (c : Fin n → F) :
    Skew.embed T.port c u = if visible x i.val t (σ i) then c i else 0 := by
  split
  next y => rw [(v₀ a).mpr y,embed_at T.port.injective]
  next y => exact embed_out (a.absent v₀ r₀ S y) _

theorem Out.plug (a : Out x T g i t u) (b : Out x T g k m v)
    (C : Matrix (Fin n) (Fin n) F) :
    Skew.plug T.port C u v = if visible x i.val t (σ i) ∧ visible x k.val m (σ k)
      then C i k else 0 := by
  by_cases y : visible x i.val t (σ i)
  · by_cases d : visible x k.val m (σ k)
    · rw [ite_eq_left (And.intro y d),(v₀ a).mpr y,(v₀ b).mpr d,plug_at]
    rw [plug_right (b.absent v₀ r₀ S d),ite_eq_right (fun z => d z.2)]
  rw [plug_left (a.absent v₀ r₀ S y),ite_eq_right (fun z => y z.1)]

end

/-! During a run of fixed rows, every wide descendant in its depth interval is part of that run. -/
section
variable (p : Sound n x)

section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem occurs.carry (a : occurs x z d) (c : occurs x z e)
    (w : i ∈ cell x d z.2) (r : row x n i = true) :
    i ∈ cell x e z.2 :=
  (in_rows.mp (show i ∈ rows (row x n) (cell x e z.2) by
    rw [← c.2,a.2];exact in_rows.mpr ⟨w,r⟩)).1

theorem occurs.overlap {z' : Key n} (a : occurs x z d) (c : occurs x z e)
    (l : d ≤ e) (v : occurs x z' e) (w : i ∈ cell x d z.2) (y : i ∈ cell x e z'.2) :
    z' = z := by
  obtain ⟨k,m,t⟩ := Seen.row .self ((layers p.own p.order _).tree _ ⟨_,y⟩) v.1
  have b := a.carry p c (lower_set p.own p.order w y l m) t
  exact (v.owner p m).2.symm.trans (c.owner p b).2

theorem occurs.start (a : occurs x z d) : onset x z ≤ d ∧ d < origin x z :=
  ((named p a).interval p).mp a

theorem occurs.later (a : occurs x z d) (m : d ≤ e) (l : e < origin x z) :
    occurs x z e := ((named p a).interval p).mpr ⟨(a.start p).1.trans m,l⟩

theorem occurs.encloses {z' : Key n} (a : occurs x z d)
    (w : z'.2 ∈ cell x d z.2) (v : Slot x z' (codeFor x z'))
    (r : d < origin x z') (u : z' ≠ z) : origin x z ≤ onset x z' := by
  by_contra! m
  have l : onset x z' < origin x z' := v.nonempty p
  have b := max_lt (a.start p).2 m
  exact u (a.overlap p (a.later p (le_max_left _ _) b) (le_max_left _ _)
    ((v.interval p).mpr ⟨le_max_right _ _,max_lt r l⟩) w
    (((v.interval p (d:=max d (onset x z'))).mpr ⟨le_max_right _ _,max_lt r l⟩).pin p))

end

/-! The inward row contains the paired head and the accumulated coefficients of axes present while the pivot was used. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (l₀ : Slice x σ h a₀) (o₀ : Split h h' a₀ a₁ j)
include l₀

def hook (x : Cabinet F) (σ : Fin n → ℕ) (z : Key n) (i : Fin n) (t : ℕ) : F :=
  if i = z.2 ∧ t = origin x z then -1
  else if max (σ z.2) (onset x z) < point x z i ∧ visible x i.val t (point x z i)
    then (if i = z.2 then 1 else 0) + fund x i.val (max (σ z.2) (onset x z)) (point x z i)
    else 0

omit p in
omit l₀ in
theorem hook_tip : hook x σ z z.2 (origin x z) = -1 :=
  ite_eq_left ⟨rfl,rfl⟩

include o₀ in
theorem hook_old (r : marked (row x n) h' a₁ z) (ne : z ≠ token (row x n) a₀ j)
    (i : Fin n) (t : ℕ) :
    hook x (raised σ a₀ j) z i t = hook x σ z i t := by
  rw [hook,hook,advance_old p l₀ o₀ r ne]

theorem hook_other (y : a₀ j = j) (w : IndexStack.wide j (fiber a₀ j))
    (u : marked (row x n) h a₀ z) (q : z ≠ token (row x n) a₀ j) :
    hook x σ z j (origin x (token (row x n) a₀ j)) = 0 := by
  have m := l₀.run y w
  have v := slot_under p l₀ u
  by_cases b : a₀ z.2 = j
  · have f := l₀.uniform _ _ (b.trans y.symm)
    have a := l₀.at_site p z.2
    rw [f,b] at a
    have r : σ z.2 < origin x z := (v.remaining p l₀).mp u
    have c := m.encloses p a v (f ▸ r) q
    have t : onset x z < origin x z := v.nonempty p
    rw [hook,ite_eq_right (fun e => (c.trans_lt t).ne e.2),ite_eq_right]
    exact fun e => (not_lt.mpr c) ((lt_of_le_of_lt (le_max_right ..) e.1).trans e.2.2)
  have d := mt (l₀.common_iff p z.2 j).mp (show a₀ z.2 ≠ a₀ j by rwa [y])
  have u : j ≠ z.2 := fun e => b (e ▸ y)
  rw [hook,ite_eq_right (fun e => u e.1),ite_eq_right]
  exact fun e => d ((lt_of_le_of_lt (le_max_left ..) e.1).trans_le (min_le_right ..))

end

/-! At creation, one term of the inward row is exactly the coefficient inserted by the bordering operation. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (l₀ : Slice x σ h a₀) (o₀ : Split h h' a₀ a₁ j)
include l₀
variable (a : Cached n x) (v₀ : Branch s π h a₀ j B P t)
  (w₀ : IndexStack.wide j (fiber a₀ j))
include a v₀ w₀

omit a v₀ w₀ in
theorem hook_away (s : a₀ j = j) (m : a₀ i ≠ j) (u : ℕ) (b : Fin n → ℕ)
    (q : σ j ≤ b j) : hook x b (token (row x n) a₀ j) i u = 0 := by
  have z := mt (l₀.common_iff p j i).mp (show a₀ j ≠ a₀ i by rw [s];exact Ne.symm m)
  have n : i ≠ j := by rintro rfl;contradiction
  rw [hook,ite_eq_right (fun e => n e.1),ite_eq_right]
  exact fun e => z ((lt_of_le_of_lt (q.trans (le_max_left ..)) e.1).trans_le (min_le_right ..))

include o₀ in
theorem hook_fresh
    (ne : ¬ marked (row x n) h' a₁ (token (row x n) a₀ j))
    (y : raised σ a₀ j i < m) :
    hook x σ (token (row x n) a₀ j) i m =
    if visible x i.val m (raised σ a₀ j i)
    then wiredPivot j (PlateUse.scalar a₀ j B) i else 0 := by
  let z := token (row x n) a₀ j
  have u := l₀.run o₀.own w₀
  have r := (u.start p).1
  have t := advance_new p l₀ o₀ w₀ ne
  by_cases b : a₀ i = j
  · have d := l₀.uniform _ _ (b.trans o₀.own.symm)
    have e : raised σ a₀ j i = σ j+1 := by rw [raised,ite_eq_left b,d]
    rw [e] at y
    have f : point x z i = σ j+1 :=
      (congrArg (fun a => min a (boundary x j.val i.val)) t).trans
        (min_eq_left ((l₀.inside p _ _ o₀.own o₀.own).mpr b))
    have l : fund x i.val (σ j) (σ j+1) = PlateUse.scalar a₀ j B i := by
      rw [← d,fund_step l₀ v₀ a b]
    change hook x σ z i m = _
    rw [hook,ite_eq_right (fun v => y.ne (v.2.trans t).symm),f,e,
      show max (σ z.2) (onset x z) = σ j from max_eq_left r,l]
    simp [wiredPivot,axis,Pi.single_apply,z,token]
  have g : i ≠ j := fun s => b (s.symm ▸ o₀.own)
  rw [hook_away p l₀ o₀.own b _ _ le_rfl]
  simp [wiredPivot,axis,g,PlateUse.scalar,replacePart,b]

end

/-! An existing inward row gains exactly one coefficient at the then exposed endpoint on each axis. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (l₀ : Slice x σ h a₀) (o₀ : Split h h' a₀ a₁ j)
include l₀
variable (a : Cached n x) (v₀ : Branch s π h a₀ j B P t)
  (w₀ : IndexStack.wide j (fiber a₀ j))
include a v₀ w₀

include o₀ in
theorem hook_again
    (r : marked (row x n) h' a₁ (token (row x n) a₀ j))
    (c : Born x i m) (y : raised σ a₀ j i < m) :
    hook x σ (token (row x n) a₀ j) i m =
    hook x (raised σ a₀ j) (token (row x n) a₀ j) i m +
      if visible x i.val m (raised σ a₀ j i) then PlateUse.scalar a₀ j B i else 0 := by
  let z := token (row x n) a₀ j
  have u := l₀.run o₀.own w₀
  have d := (u.start p).1
  have w := first_above p l₀ o₀ r o₀.own
  have f : max (σ z.2) (onset x z) = σ j := max_eq_left d
  have l : max (raised σ a₀ j z.2) (onset x z) = σ j+1 := by
    change max (raised σ a₀ j j) (onset x z) = _
    rw [raised,ite_eq_left o₀.own,max_eq_left (d.trans (Nat.le_succ _))]
  by_cases b : a₀ i = j
  · have v := l₀.uniform _ _ (b.trans o₀.own.symm)
    have e : raised σ a₀ j i = σ j+1 := by rw [raised,ite_eq_left b,v]
    have q : σ j+1 ≤ point x z i :=
      le_min w.le ((l₀.inside p _ _ o₀.own o₀.own).mpr b)
    have a₀' : fund x i.val (σ j) (point x z i) = PlateUse.scalar a₀ j B i +
        fund x i.val (σ j+1) (point x z i) := by
      rw [fund_add x _ _ (σ j+1),← v,fund_step l₀ v₀ a b]
    rw [e] at y
    change hook x σ z i m = hook x (raised σ a₀ j) z i m + _
    rw [hook,hook,f,l,e,a₀']
    by_cases h : i = j
    · subst i
      have hj : σ j+1 < point x z j := by
        have k := u.later p (Nat.le_succ _) w
        exact lt_min w ((cell_iff p.own p.order (k.pin p)).mp (k.pin p))
      have zero : PlateUse.scalar a₀ j B j = 0 := by
        simp [PlateUse.scalar,replacePart,o₀.own,v₀.info.pinned]
      simp only [zero,zero_add,ite_self,add_zero,hj,Nat.lt_of_succ_lt hj,true_and]
    have r : i ≠ z.2 := h
    have s := stable_next p u q le_rfl (.inr r) c y
    rcases q.eq_or_lt with g|g
    · rw [← g,fund_zero]
      simp [r]
    simp only [r,false_and,ite_false,zero_add,g,Nat.lt_of_succ_lt g,true_and,s]
    split_ifs <;> ring
  rw [hook_away p l₀ o₀.own b m σ le_rfl,
    hook_away p l₀ o₀.own b m _ (by simp [raised,o₀.own])]
  simp [PlateUse.scalar,replacePart,b]

end

end

/-! No two inward ends are directly connected. Updating one row can only use its value at the old port. -/
section
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem Inset.shift (d : Inset T) (a : Fin n → Fin n) (j : Fin n) (B : Plate F n)
    (e : E) (u : V) (c : Fin n → F) :
    (placed T a j B).shifted j c (T.names.extra e true) u =
    T.mat (T.names.extra e true) u -
      embed T.port c u * T.mat (T.names.extra e true) (T.port j) := by
  let U := placed T a j B
  change U.mat (T.names.extra e true) u + (-embed T.port c u) *
    U.mat (T.names.extra e true) (T.port j) + (-embed T.port c (T.names.extra e true)) *
      U.mat (T.port j) u = _
  dsimp only [U]
  rw [d.place,d.place,embed_out (d e)]
  ring

theorem inner (tr : Evolution F (row x n) root s h a₀ π T D g) :
    ∀ e f, T.mat (T.names.extra e true) (T.names.extra f true) = 0 := by
  induction tr with
  | base => exact fun e => Empty.elim e
  | @fresh E V _ _ _ h a π j B P t T D g data prev w new ih =>
    rintro (_|e) (_|f)
    · rfl
    · exact embed_out (inset prev f) _
    · change -embed T.port (wiredPivot j (PlateUse.scalar a j B)) (T.names.extra e true) = 0
      rw [embed_out (inset prev e),neg_zero]
    exact ((inset prev).place a j B e _).trans (ih _ _)
  | @again E V _ _ _ h a π j B P t T D g f data prev q v ih =>
    intro e r
    change (placed T a j B).shifted j (PlateUse.scalar a j B)
      (T.names.extra e true) (T.names.extra r true) = _
    rw [(inset prev).shift,embed_out (inset prev r),zero_mul,sub_zero,ih]
  | @reset E V _ _ _ h a π j B P t T D g data prev _ _ ih =>
    exact fun e f => ((inset prev).place a j B e _).trans (ih _ _)

def Hooked (x : Cabinet F) (σ : Fin n → ℕ) (T : Board F (Fin n) E V) (g : E → Key n) :=
  ∀ (e : E) ⦃i t u⦄, Out x T g i t u →
    T.mat (T.names.extra e true) u = hook x σ (g e) i t

end

/-! Verify the new row, the unit paired contact and the zero outward contacts when the run first creates a pair. -/
section
variable (p : Sound n x)

section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (a : Cached n x) (l₀ : Slice x σ h a₀)
variable (z₀ : Frame (row x n) root s π h a₀ j B P t T D g)
  (v₀ : Inset T) (S : Ports x (raised σ a₀ j) T g)
  (y : Hooked x (raised σ a₀ j) T g)
include a l₀ z₀ v₀ S y

omit p a l₀ v₀ S y in
theorem current_wide (q : g f = token (row x n) a₀ j) :
    IndexStack.wide j (fiber a₀ j) := by
  have o := opening z₀.fixed z₀.branch
  have r := o.continues (z₀.old.valid f)
  rw [q] at r
  obtain ⟨L,u,m,_⟩ := r
  change Seen h (fiber a₀ (a₀ j)) (a₀ j) L j at u
  rw [o.own] at u
  exact lift_wide m (u.hit (z₀.ord _ o.own)).1 u.sub j

theorem hooked_new (w : IndexStack.wide j (fiber a₀ j))
    (q : ¬ marked (row x n) (previous a₀ j B h) (pin a₀ j B) (token (row x n) a₀ j)) :
    Hooked x σ ((placed T a₀ j B).build s (PlateUse.earlier a₀ j B π) a₀ j (PlateUse.scalar a₀ j B) t)
      (Skew.cons (token (row x n) a₀ j) g) := by
  have o := opening z₀.fixed z₀.branch
  have l := l₀.pull p o
  obtain ⟨_,_,b⟩ := z₀.ok
  intro e i m u d
  rcases d.before_new with ⟨v,c,rfl⟩|⟨rfl,rfl,rfl⟩
  · cases e with
    | none =>
      exact (c.embed S z₀.old b _).trans
        (hook_fresh p l₀ o a z₀.branch w q (c.present p l z₀.old).2).symm
    | some e =>
      have ne : g e ≠ token (row x n) a₀ j := fun b => q (b ▸ z₀.old.valid e)
      exact (v₀.place a₀ j B e v).trans ((y _ c).trans
        (hook_old p l₀ o (z₀.old.valid e) ne i m))
  cases e with
  | none => exact hook_tip.symm
  | some e =>
    have ne : g e ≠ token (row x n) a₀ i := fun b => q (b ▸ z₀.old.valid e)
    exact (neg_zero : -(0:F) = 0).trans
      (hook_other p l₀ o.own w (o.continues (z₀.old.valid e)) ne).symm

end

/-! Verify the rank adjustment at an old head and the absence of an adjustment on a reset. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (a : Cached n x) (l₀ : Slice x σ h a₀)
variable (z₀ : Frame (row x n) root s π h a₀ j B P t T D g)
  (v₀ : Inset T) (S : Ports x (raised σ a₀ j) T g)
  (y : Hooked x (raised σ a₀ j) T g)
include a l₀ z₀ v₀ S y

theorem hooked_again (q : g f = token (row x n) a₀ j) (r : T.Reusable D a₀ j f) :
    Hooked x σ ((placed T a₀ j B).reuse j (PlateUse.scalar a₀ j B) f t) g := by
  have o := opening z₀.fixed z₀.branch
  have l := l₀.pull p o
  have w := current_wide z₀ q
  obtain ⟨_,_,b⟩ := z₀.ok
  intro e i m u d
  have c := d.before_reuse
  change (placed T a₀ j B).shifted j (PlateUse.scalar a₀ j B) (T.names.extra e true) u = _
  rw [v₀.shift,r.top,y _ c,y _ (.tip f),c.embed S z₀.old b]
  by_cases ne : e = f
  · subst e
    have a' := z₀.old.valid f
    rw [q] at a'
    obtain ⟨k,h⟩ := c.present p l z₀.old
    rw [hook_tip,q,mul_neg_one,sub_neg_eq_add]
    exact (hook_again p l₀ o a z₀.branch w a' k h).symm
  have t := (z₀.old.unique.ne ne).trans_eq q
  rw [hook_old p l₀ o (z₀.old.valid _) t,hook_old p l₀ o (z₀.old.valid _) t,q,
    show (token (row x n) a₀ j).2 = j from rfl,hook_other p l₀ o.own w (o.continues (z₀.old.valid e)) t,mul_zero,sub_zero]

omit a S in
theorem hooked_reset (w : ¬ IndexStack.wide j (fiber a₀ j)) :
    Hooked x σ ((placed T a₀ j B).reset a₀ j t) g := by
  have o := opening z₀.fixed z₀.branch
  intro e i m u d
  have t : g e ≠ token (row x n) a₀ j := fun t => w (current_wide z₀ t)
  exact (v₀.place a₀ j B e u).trans ((y _ d.before_reset).trans
    (hook_old p l₀ o (z₀.old.valid _) t i m))

end

/-! Direct access to the inward part of the reconstructed matrix, independent of the uncompressed length. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem hooked (a : Cached n x) (tr : Evolution F (row x n) root s h a₀ π T D g)
    (l : Slice x σ h a₀) : Hooked x σ T g := by
  induction tr generalizing σ with
  | base => exact fun e => Empty.elim e
  | fresh t prev b q ih =>
    have r := l.pull p (opening t.fixed t.branch)
    exact hooked_new p a l t (inset prev) (ports p prev r t.old) (ih r) b q
  | again t prev b q ih =>
    have r := l.pull p (opening t.fixed t.branch)
    exact hooked_again p a l t (inset prev) (ports p prev r t.old) (ih r) b q
  | reset t prev b _ ih =>
    have r := l.pull p (opening t.fixed t.branch)
    exact hooked_reset p l t (inset prev) (ih r) b

end

/-! A row stays in its run, while a column separating in the middle of that run enters a component with no further wide levels. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem together_bound (v : d < boundary x i.val j.val) (w : d < boundary x i.val k.val) :
    d < boundary x j.val k.val := by
  obtain ⟨l,a,b⟩ := (common_iff p.own p.order).mpr v
  exact (cell_iff p.own p.order b).mp ((cell_iff p.own p.order a).mpr w)

theorem nearer (v : boundary x i.val k.val < boundary x i.val j.val) :
    boundary x j.val k.val = boundary x i.val k.val := by
  apply le_antisymm
  · by_contra! h
    rw [symmetric p i j] at v
    exact (together_bound p v h).false
  by_contra! h
  exact (together_bound p (h.trans v) h).false

theorem occurs.reach (a : occurs x z d) (w : i ∈ cell x d z.2) (y : row x n i = true) :
    origin x z ≤ boundary x i.val z.2.val := by
  have v := named p a
  have b := v.last p
  have c := (cell_iff p.own p.order (a.carry p b w y)).mp (b.pin p)
  unfold origin
  omega

theorem occurs.lost (a : occurs x z d) (w : k ∈ cell x d z.2)
    (l : d < b) (q : boundary x z.2.val k.val = b) (h : b < origin x z) :
    extent x k.val = b ∧ Slot x z (pick x k.val) := by
  have u := a.later p (show d ≤ b-1 by omega) (show b-1 < origin x z by omega)
  have e := u.common p (i:=k) (by omega)
  obtain ⟨l₀,t⟩ := u.owner p e
  have m := (before_wide p l₀).1
  have r : extent x k.val = b := by
    by_contra! y
    have r := wide_before p (show b < extent x k.val by omega)
    have f := occurs_of p r
    have v : k ∈ cell x b (stamp x k b).2 := location p (big_depth p r)
    have g := a.overlap p (a.later p l.le h) l.le f w v
    rw [g] at v
    exact (ne_of_lt ((cell_iff p.own p.order ((a.later p l.le h).pin p)).mp v)) q.symm
  obtain ⟨_,_,v,_⟩ := read_below p m
  exact ⟨r,t ▸ (before_wide p l₀).2 (by omega)⟩

end

end

end NR53.Phys.Bands.Level
