import WLMI.Circuits.Subband

/-! # Efficient renamings of the coordinates of a tensor family -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

abbrev Route (U V : Band) := ∀ t, U.Obj t → V.Obj t

def Regular (U V : Band) (f : Route U V) :=
  ∀ {C : Scope} {x : C.Item U}, Rep C U x → Rep C V (fun p w => f p.t (x p w))

structure Shuffle (U V : Band) where
  act : Route U V
  run : Regular U V act
  bij : ∀ᶠ t in atTop, Bijective (act t)

namespace Shuffle

def toRight (f : Shuffle U V) : Route V U :=
  fun t y => Function.invFun (f.act t) y

theorem left (f : Shuffle U V) :
    ∀ᶠ t in atTop, LeftInverse (f.toRight t) (f.act t) :=
  f.bij.mono fun _ h => leftInverse_invFun h.1

theorem right (f : Shuffle U V) :
    ∀ᶠ t in atTop, RightInverse (f.toRight t) (f.act t) :=
  f.bij.mono fun _ h => rightInverse_invFun h.2

theorem back (f : Shuffle U V) : Regular V U f.toRight := by
  intro C y hy
  let P (p : Stage) (w : C.D p) (i : Fin (U.n p.t)) :=
    f.act p.t ((U.num p.t).symm i) = y p w
  have ht := NatG.pickFin (C:=C) (P:=P) (NatG.slot U.size) (Fits.cap U.size)
    ((f.run (U.read C)).eq (hy.each _))
  refine ht.congr ?_
  filter_upwards [eventually_height f.right,eventually_height f.left] with p hr hl
  intro w
  have h : ∃ i, P p w i := ⟨U.num p.t (f.toRight p.t (y p w)),by simp [P,hr _]⟩
  obtain ⟨i,e,hi⟩ := pickFin_spec h
  dsimp only [P] at hi
  rw [← e,← hi,hl _]; simp

def symm (f : Shuffle U V) : Shuffle V U := by
  refine ⟨_,f.back,?_⟩
  filter_upwards [f.left,f.right] with t hl hr
  exact ⟨hr.injective,hl.surjective⟩

def refl (U : Band) : Shuffle U U :=
  ⟨fun _ => id,fun h => h,Eventually.of_forall fun _ => bijective_id⟩

def trans (f : Shuffle U V) (g : Shuffle V W) : Shuffle U W :=
  ⟨fun t x => g.act t (f.act t x),fun h => g.run (f.run h),
    (f.bij.and g.bij).mono fun _ a => a.2.comp a.1⟩

def pair (f : Shuffle U W) (g : Shuffle V T) : Shuffle (U ⊠ᵦ V) (W ⊠ᵦ T) := by
  refine ⟨fun t x => (f.act t x.1,g.act t x.2),fun h =>
    (f.run h.fst).pair (g.run h.snd),?_⟩
  filter_upwards [f.bij,g.bij] with t hf hg
  exact ((Equiv.ofBijective _ hf).prodCongr (Equiv.ofBijective _ hg)).bijective

def ofEquiv (e : ∀ t, U.Obj t ≃ V.Obj t)
    (h : Regular U V (fun t => e t)) : Shuffle U V :=
  ⟨_,h,Eventually.of_forall fun _ => (e _).bijective⟩

def swap (U V : Band) : Shuffle (U ⊠ᵦ V) (V ⊠ᵦ U) :=
  ofEquiv (fun _ => Equiv.prodComm _ _) fun h => h.snd.pair h.fst

def assoc (U V W : Band) : Shuffle ((U ⊠ᵦ V) ⊠ᵦ W) (U ⊠ᵦ V ⊠ᵦ W) :=
  ofEquiv (fun _ => Equiv.prodAssoc _ _ _) fun h => h.fst.fst.pair (h.fst.snd.pair h.snd)

def drop (U : Band) : Shuffle (U ⊠ᵦ Band.single) U :=
  ofEquiv (fun _ => Equiv.prodUnique _ Unit) fun h => h.fst

end Shuffle
end WLMI.Design
end

/-!
# Tensor families modulo generated permutations

Only uniform renamings are allowed, even if a different bijection
exists separately for every height.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

structure Frame where
  X : Band
  Y : Band
  Z : Band
  val : ∀ p : Stage, X.Obj p.t → Y.Obj p.t → Z.Obj p.t → p.K

namespace Frame
variable {P Q S R : Frame}

abbrev form (P : Frame) (p : Stage) := tri (P.val p)

abbrev box (P Q : Frame) : Frame :=
  ⟨P.X ⊠ᵦ Q.X,P.Y ⊠ᵦ Q.Y,P.Z ⊠ᵦ Q.Z,
    fun p x y z => P.val p x.1 y.1 z.1 * Q.val p x.2 y.2 z.2⟩

abbrev flip (P : Frame) : Frame := ⟨P.X,P.Z,P.Y,fun p x y z => P.val p x z y⟩
abbrev rev (P : Frame) : Frame := ⟨P.Y,P.X,P.Z,fun p x y z => P.val p y x z⟩

abbrev unit : Frame := ⟨.single,.single,.single,fun _ _ _ _ => 1⟩

def Iso (P Q : Frame) : Prop :=
  ∃ (a : Shuffle P.X Q.X) (b : Shuffle P.Y Q.Y) (c : Shuffle P.Z Q.Z),
    ∀ᶠ p in stages, ∀ i j k,
      P.val p i j k = Q.val p (a.act p.t i) (b.act p.t j) (c.act p.t k)

theorem Iso.refl (P : Frame) : P.Iso P :=
  ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun _ _ _ _ => rfl⟩

theorem Iso.symm (h : P.Iso Q) : Q.Iso P := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨a.symm,b.symm,c.symm,?_⟩
  filter_upwards [eventually_height a.right,eventually_height b.right,eventually_height c.right,h]
    with p ha hb hc h
  intro i j k
  simpa only [Shuffle.symm,ha _,hb _,hc _] using (h (a.toRight _ i) (b.toRight _ j) (c.toRight _ k)).symm

theorem Iso.trans (h : P.Iso Q) (g : Q.Iso S) : P.Iso S := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨d,e,f,g⟩ := g
  exact ⟨a.trans d,b.trans e,c.trans f,(h.and g).mono fun _ m i j k =>
    (m.1 i j k).trans (m.2 ..)⟩

instance equiv : Setoid Frame := ⟨Iso,⟨Iso.refl,Iso.symm,Iso.trans⟩⟩

theorem Iso.box (h : P.Iso S) (g : Q.Iso R) : (P.box Q).Iso (S.box R) := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨d,e,f,g⟩ := g
  refine ⟨a.pair d,b.pair e,c.pair f,?_⟩
  filter_upwards [h,g] with p h g
  intro x y z
  exact congrArg₂ (·*·) (h x.1 y.1 z.1) (g x.2 y.2 z.2)

theorem Iso.flip (h : P.Iso Q) : P.flip.Iso Q.flip := by
  obtain ⟨a,b,c,h⟩ := h
  exact ⟨a,c,b,h.mono fun _ h i j k => h i k j⟩

theorem Iso.rev (h : P.Iso Q) : P.rev.Iso Q.rev := by
  obtain ⟨a,b,c,h⟩ := h
  exact ⟨b,a,c,h.mono fun _ h i j k => h j i k⟩

theorem box_comm (P Q : Frame) : (P.box Q).Iso (Q.box P) :=
  ⟨.swap _ _,.swap _ _,.swap _ _,Eventually.of_forall fun _ _ _ _ => mul_comm ..⟩

theorem box_assoc (P Q S : Frame) : ((P.box Q).box S).Iso (P.box (Q.box S)) :=
  ⟨.assoc _ _ _,.assoc _ _ _,.assoc _ _ _,Eventually.of_forall fun _ _ _ _ => mul_assoc ..⟩

theorem box_unit (P : Frame) : (P.box unit).Iso P :=
  ⟨.drop _,.drop _,.drop _,Eventually.of_forall fun _ _ _ _ => mul_one _⟩

end Frame
variable {P Q S R : Frame}

def Family := Quotient Frame.equiv
def family (P : Frame) : Family := Quotient.mk _ P
theorem same (h : P.Iso Q) : family P = family Q := Quotient.sound h
theorem family_iff : family P = family Q ↔ P.Iso Q :=
  ⟨Quotient.exact,same⟩

namespace Family

instance : One Family := ⟨family Frame.unit⟩
instance : Mul Family := ⟨fun P Q => Quotient.liftOn₂ P Q (fun p q => family (p.box q))
  fun _ _ _ _ h g => same (Frame.Iso.box h g)⟩
theorem box (P Q : Frame) : family (P.box Q) = family P * family Q := rfl
instance : CommMonoid Family where
  mul_assoc P Q S := Quotient.inductionOn₃ P Q S fun p q s => same (Frame.box_assoc p q s)
  one_mul P := Quotient.inductionOn P fun p => same ((Frame.box_comm _ p).trans p.box_unit)
  mul_one P := Quotient.inductionOn P fun p => same p.box_unit
  mul_comm P Q := Quotient.inductionOn₂ P Q fun p q => same (Frame.box_comm p q)

def flip (P : Family) : Family :=
  Quotient.liftOn P (fun p => family p.flip) fun _ _ h => same (Frame.Iso.flip h)

@[simp] theorem flip_mul (P Q : Family) : flip (P*Q) = flip P * flip Q :=
  Quotient.inductionOn₂ P Q fun _ _ => rfl

@[simp] theorem flip_flip (P : Family) : flip (flip P) = P :=
  Quotient.inductionOn P fun _ => rfl

@[simp] theorem flip_pow (P : Family) (n : ℕ) : flip (P^n) = flip P ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ,flip_mul,ih,← pow_succ]

end Family
end WLMI.Design
end

/-! # Passing between enumerations of the same size -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

def sameIndex (h : U.n t = V.n t) : U.Obj t ≃ V.Obj t :=
  (U.num t).trans ((finCongr h).trans (V.num t).symm)

def Shuffle.index (h : ∀ᶠ t in atTop, U.n t = V.n t) : Shuffle U V := by
  let f : Route U V := fun t x =>
    if e : U.n t = V.n t then sameIndex (U:=U) (V:=V) e x else Classical.ofNonempty
  refine ⟨f,?_,?_⟩
  · intro C x hx
    refine hx.nat.congr ?_
    filter_upwards [eventually_height h] with p h
    intro i
    simp [f,h,sameIndex]
  · filter_upwards [h] with t h
    simp [f,h]

theorem Shuffle.size (f : Shuffle U V) :
    ∀ᶠ t in atTop, U.n t = V.n t := by
  filter_upwards [f.bij] with t h
  rw [←U.card,←V.card]
  exact Fintype.card_congr (Equiv.ofBijective _ h)

theorem Shuffle.delta (f : Shuffle U V) :
    ∀ᶠ t in atTop, ∀ (K : Type) [Field K] (x y : U.Obj t),
      (Weave.delta x y : K) = Weave.delta (f.act t x) (f.act t y) := by
  filter_upwards [f.bij] with t h
  intro K _ x y
  exact (delta_equiv (Equiv.ofBijective _ h) x y).symm

def Band.numbers (a : ℕ → ℕ) : Band :=
  if h : Expo a then
    Band.fin (a:=fun t => max 1 (a t))
      (((Expo.const 1).add h).down (Eventually.of_forall fun t => max_le (by omega) (by omega)))
      (fun _ => le_max_left ..)
  else .single

theorem Band.numbers_n (ha : Expo a) : (Band.numbers a).n = fun t => max 1 (a t) := by
  simp [Band.numbers,ha,Band.fin]

theorem Band.ord (ha : Expo a) (hp : Pos a) : ∀ᶠ t in atTop, (Band.numbers a).n t = a t := by
  rw [numbers_n ha]
  exact hp.mono fun _ h => max_eq_right h

abbrev Frame.az (U : Band) : Frame :=
  ⟨U,U,.single,fun _ x y _ => delta x y⟩
abbrev Frame.byAxis (U : Band) : Frame :=
  ⟨U,.single,U,fun _ x _ z => delta x z⟩
abbrev Frame.cx (U : Band) : Frame :=
  ⟨.single,U,U,fun _ _ y z => delta y z⟩
abbrev Frame.diag (U : Band) : Frame :=
  ⟨U,U,U,fun _ x y z => delta x y * delta x z⟩

def aa (a : ℕ → ℕ) := family (Frame.az (Band.numbers a))
def bb (a : ℕ → ℕ) := family (Frame.byAxis (Band.numbers a))
def cc (a : ℕ → ℕ) := family (Frame.cx (Band.numbers a))
def dd (a : ℕ → ℕ) := family (Frame.diag (Band.numbers a))
def hh (a : ℕ → ℕ) := dd a * aa a * bb a * cc a

end WLMI.Design
end

/-! # Arithmetic of the four shared-coordinate tensors -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

def ordinal (h : ∀ᶠ t in atTop, U.n t = a t) : Shuffle U (Band.numbers a) :=
  let he := U.size.down (h.mono fun _ e => e.ge)
  let hp : Pos a := h.mono fun t e => (U.nonzero t).trans e.le
  .index ((h.and (Band.ord he hp)).mono fun _ e => e.1.trans e.2.symm)

theorem aa_eq (U : Band) (h : ∀ᶠ t in atTop, U.n t = a t) :
    family (Frame.az U) = aa a := by
  let u := ordinal h
  apply same
  refine ⟨u,u,.refl _,?_⟩
  filter_upwards [eventually_height u.delta] with p h
  intro x y z
  exact h p.K x y

theorem aa_merge (U V : Band) :
    family (Frame.az (U ⊠ᵦ V)) = family (Frame.az U)*family (Frame.az V) := by
  symm
  apply same
  refine ⟨.refl _,.refl _,.drop _,Eventually.of_forall fun p x y z => ?_⟩
  change (delta x.1 y.1 : p.K) * (delta x.2 y.2) = delta x y
  rw [delta_pair]

@[simp] theorem aa_one : aa (fun _ => 1) = 1 := by
  rw [← aa_eq Band.single (Eventually.of_forall fun _ => Fintype.card_unit)]
  apply same
  refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  change (delta x y : p.K) = 1
  rw [Subsingleton.elim y x]; simp

theorem aa_mul (ha : Expo a) (hb : Expo b) (pa : Pos a) (pb : Pos b) :
    aa (fun t => a t*b t) = aa a * aa b := by
  rw [← aa_eq (Band.numbers a ⊠ᵦ Band.numbers b) (a:=fun t => a t*b t)
    ((Band.ord ha pa).and (Band.ord hb pb) |>.mono fun _ e =>
      congrArg₂ (·*·) e.1 e.2)]
  exact aa_merge _ _

theorem aa_pow (ha : Expo a) (pa : Pos a) (k : ℕ) :
    aa (fun t => a t^k) = aa a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    rw [aa_mul (ha.pow k) ha (pa.mono fun _ h => Nat.one_le_pow _ _ h) pa,ih]

theorem bb_eq (U : Band) (h : ∀ᶠ t in atTop, U.n t = a t) :
    family (Frame.byAxis U) = bb a := by
  let u := ordinal h
  apply same
  refine ⟨u,.refl _,u,?_⟩
  filter_upwards [eventually_height u.delta] with p h
  intro x y z
  exact h p.K x z

theorem bb_merge (U V : Band) :
    family (Frame.byAxis (U ⊠ᵦ V)) = family (Frame.byAxis U)*family (Frame.byAxis V) := by
  symm
  apply same
  refine ⟨.refl _,.drop _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  change (delta x.1 z.1 : p.K) * (delta x.2 z.2) = delta x z
  rw [delta_pair]

@[simp] theorem bb_one : bb (fun _ => 1) = 1 := by
  rw [← bb_eq Band.single (Eventually.of_forall fun _ => Fintype.card_unit)]
  apply same
  refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  change (delta x z : p.K) = 1
  rw [Subsingleton.elim z x]; simp

theorem bb_mul (ha : Expo a) (hb : Expo b) (pa : Pos a) (pb : Pos b) :
    bb (fun t => a t*b t) = bb a * bb b := by
  rw [← bb_eq (Band.numbers a ⊠ᵦ Band.numbers b) (a:=fun t => a t*b t)
    ((Band.ord ha pa).and (Band.ord hb pb) |>.mono fun _ e =>
      congrArg₂ (·*·) e.1 e.2)]
  exact bb_merge _ _

theorem bb_same (ha : Expo a) (pa : Pos a) (h : ∀ᶠ t in atTop, a t = b t) :
    bb a = bb b :=
  bb_eq _ (((Band.ord ha pa).and h).mono fun _ e => e.1.trans e.2)

theorem bb_pow (ha : Expo a) (pa : Pos a) (k : ℕ) :
    bb (fun t => a t^k) = bb a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    rw [bb_mul (ha.pow k) ha (pa.mono fun _ h => Nat.one_le_pow _ _ h) pa,ih]

theorem cc_eq (U : Band) (h : ∀ᶠ t in atTop, U.n t = a t) :
    family (Frame.cx U) = cc a := by
  let u := ordinal h
  apply same
  refine ⟨.refl _,u,u,?_⟩
  filter_upwards [eventually_height u.delta] with p h
  intro x y z
  exact h p.K y z

theorem cc_merge (U V : Band) :
    family (Frame.cx (U ⊠ᵦ V)) = family (Frame.cx U)*family (Frame.cx V) := by
  symm
  apply same
  refine ⟨.drop _,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  change (delta y.1 z.1 : p.K) * (delta y.2 z.2) = delta y z
  rw [delta_pair]

@[simp] theorem cc_one : cc (fun _ => 1) = 1 := by
  rw [← cc_eq Band.single (Eventually.of_forall fun _ => Fintype.card_unit)]
  apply same
  refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  change (delta y z : p.K) = 1
  rw [Subsingleton.elim z y]; simp

theorem cc_mul (ha : Expo a) (hb : Expo b) (pa : Pos a) (pb : Pos b) :
    cc (fun t => a t*b t) = cc a * cc b := by
  rw [← cc_eq (Band.numbers a ⊠ᵦ Band.numbers b) (a:=fun t => a t*b t)
    ((Band.ord ha pa).and (Band.ord hb pb) |>.mono fun _ e =>
      congrArg₂ (·*·) e.1 e.2)]
  exact cc_merge _ _

theorem cc_same (ha : Expo a) (pa : Pos a) (h : ∀ᶠ t in atTop, a t = b t) :
    cc a = cc b :=
  cc_eq _ (((Band.ord ha pa).and h).mono fun _ e => e.1.trans e.2)

theorem cc_pow (ha : Expo a) (pa : Pos a) (k : ℕ) :
    cc (fun t => a t^k) = cc a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    rw [cc_mul (ha.pow k) ha (pa.mono fun _ h => Nat.one_le_pow _ _ h) pa,ih]

theorem dd_eq (U : Band) (h : ∀ᶠ t in atTop, U.n t = a t) :
    family (Frame.diag U) = dd a := by
  let u := ordinal h
  apply same
  refine ⟨u,u,u,?_⟩
  filter_upwards [eventually_height u.delta] with p h
  intro x y z
  exact congrArg₂ (·*·) (h p.K x y) (h p.K x z)

theorem dd_merge (U V : Band) :
    family (Frame.diag (U ⊠ᵦ V)) = family (Frame.diag U)*family (Frame.diag V) := by
  symm
  apply same
  refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  change (delta x.1 y.1 * delta x.1 z.1 : p.K) * (delta x.2 y.2 * delta x.2 z.2) = delta x y * delta x z
  rw [delta_pair,delta_pair]; ac_rfl

@[simp] theorem dd_one : dd (fun _ => 1) = 1 := by
  rw [← dd_eq Band.single (Eventually.of_forall fun _ => Fintype.card_unit)]
  apply same
  refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
  change (delta x y * delta x z : p.K) = 1
  rw [Subsingleton.elim y x,Subsingleton.elim z x]; simp

theorem dd_mul (ha : Expo a) (hb : Expo b) (pa : Pos a) (pb : Pos b) :
    dd (fun t => a t*b t) = dd a * dd b := by
  rw [← dd_eq (Band.numbers a ⊠ᵦ Band.numbers b) (a:=fun t => a t*b t)
    ((Band.ord ha pa).and (Band.ord hb pb) |>.mono fun _ e =>
      congrArg₂ (·*·) e.1 e.2)]
  exact dd_merge _ _

theorem dd_same (ha : Expo a) (pa : Pos a) (h : ∀ᶠ t in atTop, a t = b t) :
    dd a = dd b :=
  dd_eq _ (((Band.ord ha pa).and h).mono fun _ e => e.1.trans e.2)

theorem dd_pow (ha : Expo a) (pa : Pos a) (k : ℕ) :
    dd (fun t => a t^k) = dd a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    rw [dd_mul (ha.pow k) ha (pa.mono fun _ h => Nat.one_le_pow _ _ h) pa,ih]

end WLMI.Design
end

/-! # Flipping the roles of the second and third encoder -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

@[simp] theorem hh_one : hh (fun _ => 1) = 1 := by simp [hh]

theorem hh_mul (ha : Expo a) (hb : Expo b) (pa : Pos a) (pb : Pos b) :
    hh (fun t => a t*b t) = hh a * hh b := by
  simp only [hh,aa_mul ha hb pa pb,bb_mul ha hb pa pb,cc_mul ha hb pa pb,
    dd_mul ha hb pa pb]
  ac_rfl

theorem flip_aa (a : ℕ → ℕ) : (aa a).flip = bb a := rfl

theorem flip_bb (a : ℕ → ℕ) : (bb a).flip = aa a := rfl

theorem flip_cc (a : ℕ → ℕ) : (cc a).flip = cc a := by
  apply same
  refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p _ y z => ?_⟩
  change (delta z y : p.K) = delta y z
  by_cases h : y = z
  · subst z; rfl
  · rw [delta_ne h,delta_ne (Ne.symm h)]

theorem flip_dd (a : ℕ → ℕ) : (dd a).flip = dd a := by
  apply same
  exact ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun _ _ _ _ => mul_comm ..⟩

theorem flip_hh (a : ℕ → ℕ) : (hh a).flip = hh a := by
  simp only [hh,Family.flip_mul,flip_aa,flip_bb,flip_cc,flip_dd]
  ac_rfl

end WLMI.Design
end
