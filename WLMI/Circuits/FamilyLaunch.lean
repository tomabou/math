import WLMI.Circuits.PowerLoad

/-! # Sampling on a distinguished leg by sparse layers -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker
variable {P Q R S : Frame} {F G H L : Family}

open Nodes
variable {r : Bool} {J : Band}
variable {s : ∀ t, U.Obj t → ℕ} {f : Route U V}

def ExpIndex (U : Band) (n : ℕ → ℕ) (s : ∀ t, U.Obj t → ℕ) :=
  (∀ {C : Scope} {x : C.Item U}, Rep C U x → NatG C (fun p w => s p.t (x p w))) ∧
    (∀ᶠ t in atTop, ∀ x, s t x < n t)

abbrev valueIndex (n : ℕ → ℕ) (U : Band) (s : ∀ t, U.Obj t → ℕ)
    (p : Stage) (j : Fin (n p.t)) (x : U.Obj p.t) :=
  Nodes.tone p j ^ s p.t x

variable (hn : Poly n) (pn : ∀ t, 1 ≤ n t)

abbrev scaled (hn : Poly n) (pn : ∀ t, 1 ≤ n t)
    {U V : Band} (f : Route U V) (s : ∀ t, U.Obj t → ℕ) :
    Mat (Band.fin hn.expo pn ⊠ᵦ V) U :=
  fun p => sample (f p.t) (valueIndex n U s p)

abbrev firstScaled (hn : Poly n) (pn : ∀ t, 1 ≤ n t) (a : ℕ → ℕ)
    {U V : Band} (f : Route U V) (s : ∀ t, U.Obj t → ℕ) :
    Mat (Band.fin hn.expo pn ⊠ᵦ V) U :=
  fun p => sample (f p.t) (fun j x =>
    Nodes.coefficient n p (a p.t) j.val * valueIndex n U s p j x)

include hn in
theorem scaled_power (hs : ExpIndex U n s)
    {x : C.Item U} (hx : Rep C U x)
    {j : ∀ p, C.D p → Fin (n p.t)} (hj : NatG C (fun p w => (j p w).val)) :
    KG C (fun p w => valueIndex n U s p (j p w) (x p w)) := by
  apply KG.pow (Nodes.generate hj) (hs.1 hx)
  exact Fits.bound hn.expo ((eventually_height hs.2).mono fun _ h _ => (h _).le)

theorem scaled_entries (hf : Regular U V f) (hs : ExpIndex U n s) :
    Entries (scaled hn pn f s) := by
  intro C x y hx hy
  exact KG.mul (KG.delta hx.snd (hf hy))
    (scaled_power hn hs hy (j:=fun p w => (x p w).1) hx.fst.nat)

theorem first_entries (ha : Expo a) (hp : ∀ᶠ t in atTop, a t < n t)
    (hf : Regular U V f) (hs : ExpIndex U n s) :
    Entries (firstScaled hn pn a f s) := by
  intro C x y hx hy
  have b := Nodes.get hn.expo (NatG.slot ha) hx.fst.nat
    ((eventually_height hp).mono fun _ h _ => h)
  exact KG.mul (KG.delta hx.snd (hf hy))
    (KG.mul b (scaled_power hn hs hy (j:=fun p w => (x p w).1) hx.fst.nat))

theorem sparse_sample {I X Y K : Type} [Fintype I] [Fintype X] [Fintype Y] [Field K]
    (g : Y → X) (v : I → Y → K) : nz (sample g v) ≤ count Y*count I := by
  rw [←nz_transpose]
  refine nz_group (fun _ i => i.1) _ ?_
  rintro x ⟨i,j⟩ ⟨a,b⟩ h k e
  have h₁ : j = g x := by
    by_contra e; exact h (by simp [sample,delta_ne e])
  have h₂ : b = g x := by
    by_contra e; exact k (by simp [sample,delta_ne e])
  exact Prod.ext e (h₁.trans h₂.symm)

theorem sampled_fast (ha : Expo a) (hp : ∀ᶠ t in atTop, a t < n t)
    (hf : Regular U V f) (hs : ExpIndex U n s) (h : ∀ᶠ t in atTop, U.n t ≤ V.n t) :
    Efficient (firstScaled hn pn a f s) := by
  apply Efficient.flat (first_entries hn pn ha hp hf hs) (Poly.const 4)
  filter_upwards [eventually_height h] with p h
  have c := sparse_sample (f p.t) (fun j x =>
    Nodes.coefficient n p (a p.t) (j:Fin (n p.t)).val * valueIndex n U s p j x)
  rw [U.card,show count (Fin (n p.t)) = n p.t from Fintype.card_fin _,mul_comm] at c
  have he : 1 ≤ n p.t*V.n p.t := Nat.mul_pos (pn p.t) (V.nonzero _)
  have hc := c.trans (Nat.mul_le_mul_left _ h)
  have hv := h.trans (Nat.le_mul_of_pos_left _ (pn p.t))
  change 1+n p.t*V.n p.t+U.n p.t+nz (sample _ _) ≤ 4*(n p.t*V.n p.t)
  apply le_trans (Nat.add_le_add_left hc _)
  omega

end WLMI.Design
end

/-! # Recovering one specified total degree, with either choice of long axis -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker
variable {P Q R S : Frame} {F G H L : Family}

open Nodes
variable {r : Bool} {J : Band}

structure Location (U V : Band) (n : ℕ → ℕ) where
  addr : Route U V
  degree : ∀ t, U.Obj t → ℕ
  locate : Regular U V addr
  price : ExpIndex U n degree

variable {x : Location Q.X P.X n} {y : Location Q.Y P.Y n} {z : Location Q.Z P.Z n}

def Selected (P Q : Frame) (x : Location Q.X P.X n) (y : Location Q.Y P.Y n)
    (z : Location Q.Z P.Z n) (a : ℕ → ℕ) :=
  ∀ᶠ p in stages, ∀ i j k,
    x.degree p.t i + y.degree p.t j + z.degree p.t k < n p.t ∧
    Q.val p i j k = delta (a p.t) (x.degree p.t i + y.degree p.t j + z.degree p.t k) *
      P.val p (x.addr p.t i) (y.addr p.t j) (z.addr p.t k)

theorem Selected.rev (h : Selected P Q x y z a) : Selected P.rev Q.rev y x z a := by
  filter_upwards [h] with p h
  intro j i k
  rw [add_comm (y.degree ..)]
  exact h i j k

theorem Selected.step (h : Selected P Q x y z a) (hn : Poly n) (pn : ∀ t, 1 ≤ n t)
    (ha : Expo a) (hp : ∀ᶠ t in atTop, a t < n t)
    (hs : ∀ᶠ t in atTop, Q.X.n t ≤ P.X.n t) :
    (Frame.box (Frame.diag (Band.fin hn.expo pn)) P).Step Q := by
  refine ⟨(eventually_height hs).mono fun p e =>
    e.trans (Nat.le_mul_of_pos_left _ (pn p.t)),_,_,_,
    sampled_fast hn pn ha hp x.locate x.price hs,scaled_entries hn pn y.locate y.price,
    scaled_entries hn pn z.locate z.price,?_⟩
  filter_upwards [h,Nodes.exact_row hn] with p h e
  let _ : NeZero (n p.t) := ⟨Nat.ne_of_gt (pn _)⟩
  apply Tri.Maps.plus (I:=Fin (n p.t)) (P:=P.form p) (Q:=Q.form p)
  intro i j k
  obtain ⟨h₁,h₂⟩ := h i j k
  apply h₂.trans
  rw [← e _ _ h₁,sum_mul]
  apply sum_congr rfl; intro u _
  simp only [scaled,firstScaled,sample,Matrix.of_apply,valueIndex,Tri.eval_sample,
    Frame.form,tri,pow_add,mul_assoc]

theorem Selected.facing (h : Selected P Q x y z a) (r : Bool)
    (hn : Poly n) (pn : ∀ t, 1 ≤ n t)
    (ha : Expo a) (hp : ∀ᶠ t in atTop, a t < n t)
    (hs : ∀ᶠ t in atTop, (facing r Q).X.n t ≤ (facing r P).X.n t) :
    Moves (dd n * family (facing r P)) (family (facing r Q)) := by
  rw [←dd_eq (Band.fin hn.expo pn) (a:=n) (Eventually.of_forall fun _ => rfl)]
  cases r
  · exact (h.step hn pn ha hp hs).apply
  · exact (h.rev.step hn pn ha hp hs).apply

end WLMI.Design
end

/-! # Generating the degree and destination of each digit tuple -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker
variable {P Q R S : Frame} {F G H L : Family}

open Nodes
variable {r : Bool} {J : Band}

namespace Lattice
variable {L : Lattice}
  {x : C.Item L.inX} {y : C.Item L.inY}

abbrev rate (L : Lattice) (t : ℕ) := Weave.peak (L.a t) (L.b t) (L.d t)
abbrev span (L : Lattice) (t : ℕ) := width (L.a t) (L.b t) (L.d t)

theorem rate_poly (L : Lattice) : Poly L.rate :=
  L.sd.mul ((Poly.const 3).mul (L.sc.pow 2))
theorem span_poly (L : Lattice) : Poly L.span :=
  ((Poly.const 3).mul L.rate_poly).add (Poly.const 1)
theorem positive (L : Lattice) (t : ℕ) : 1 ≤ L.span t := Nat.succ_pos _
theorem enough (L : Lattice) (t : ℕ) : L.rate t < L.span t := by
  unfold span rate width; omega

abbrev rowNumber (L : Lattice) (C : Scope) : C.Aux := fun p _ => L.d p.t

theorem digitsX (h : Rep C L.inX x) : NatG (C.each (L.rowNumber C))
    (fun p i => (x p i.1 i.2).val) := by
  let D := C.each (L.rowNumber C)
  exact (Rep.digit (C:=D) (i:=fun _ v => v.2) (U:=L.A) (d:=L.d) (h:=L.grid_short.x)
    (h.each _) L.sd.expo (NatG.index (L.rowNumber C))).nat

theorem digitsY (h : Rep C L.inY y) : NatG (C.each (L.rowNumber C))
    (fun p i => (y p i.1 i.2).val) := by
  let D := C.each (L.rowNumber C)
  exact (Rep.digit (C:=D) (i:=fun _ v => v.2) (U:=L.B) (d:=L.d) (h:=L.grid_short.y)
    (h.each _) L.sd.expo (NatG.index (L.rowNumber C))).nat

theorem incline (hx : Rep C L.inX x) (hy : Rep C L.inY y) :
    Rep C L.inZ (fun p w => incl (x p w) (y p w)) :=
  Rep.word L.sd.expo ((digitsX hx).add (digitsY hy))

theorem degreeX (hx : Rep C L.inX x) :
    NatG C (fun p w => xp (x p w)) := by
  unfold xp
  exact NatG.sumFin (NatG.slot L.sd.expo) (Fits.cap L.sd.expo) ((digitsX hx).mul (digitsX hx))

theorem degreeY (hx : Rep C L.inX x) (hy : Rep C L.inY y) :
    NatG C (fun p w => yp (x p w) (y p w)) := by
  unfold yp line
  have u := digitsX hx
  exact NatG.sumFin (NatG.slot L.sd.expo) (Fits.cap L.sd.expo)
    ((u.mul u).add (((NatG.const 2).mul u).mul (digitsY hy)))

theorem degreeZ (hx : Rep C L.inX x) (hy : Rep C L.inY y) :
    NatG C (fun p w => zp (x p w) (y p w)) := by
  unfold zp times
  have u := digitsX hx
  have ht : Poly (fun t => Weave.pad (L.a t) (L.b t)) := (Poly.const 3).mul (L.sc.pow 2)
  exact NatG.sumFin (NatG.slot L.sd.expo) (Fits.cap L.sd.expo)
    (NatG.sub (NatG.slot ht.expo) (((NatG.const 2).mul u).mul (u.add (digitsY hy))))

end Lattice
end WLMI.Design
end

/-! # Address, interpolation degree and support of the separated blocks -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker
variable {P Q R S : Frame} {F G H L : Family}

open Nodes
variable {r : Bool} {J : Band}

namespace Lattice
variable (L : Lattice) (s : Region J P Q)

abbrev source (P : Frame) := P.box L.field
abbrev target (J : Band) (Q : Frame) :=
  (Frame.diag J).box (Q.box (Frame.cx L.inY))

def dstX (s : Region J P Q) : Location (L.target J Q).X (L.source P).X L.span where
  addr t x := (s.x t (x.1,x.2.1),embed J L.inX t x.1)
  degree t x := xp (embed J L.inX t x.1)
  locate := fun h => (s.gx (h.fst.pair h.snd.fst)).pair (embed_run _ _ h.fst)
  price := ⟨fun h => degreeX (embed_run _ _ h.fst),Eventually.of_forall fun t _ =>
    (xp_le _ (L.b t)).trans_lt (L.enough t)⟩

def dstY (s : Region J P Q) : Location (L.target J Q).Y (L.source P).Y L.span where
  addr t y := (s.y t (y.1,y.2.1),y.2.2)
  degree t y := yp (embed J L.inX t y.1) y.2.2
  locate := fun h => (s.gy (h.fst.pair h.snd.fst)).pair h.snd.snd
  price := ⟨fun h => degreeY (embed_run _ _ h.fst) h.snd.snd,Eventually.of_forall fun t _ =>
    (yp_le _ _).trans_lt (L.enough t)⟩

def dstZ (s : Region J P Q) : Location (L.target J Q).Z (L.source P).Z L.span where
  addr t z := (s.z t (z.1,z.2.1),incl (embed J L.inX t z.1) z.2.2)
  degree t z := zp (embed J L.inX t z.1) z.2.2
  locate := fun h => (s.gz (h.fst.pair h.snd.fst)).pair
    (incline (embed_run _ _ h.fst) h.snd.snd)
  price := ⟨fun h => degreeZ (embed_run _ _ h.fst) h.snd.snd,Eventually.of_forall fun t _ =>
    (zp_le _ _).trans_lt (L.enough t)⟩

theorem bounded (t : ℕ) (x : (L.target J Q).X.Obj t) (y : (L.target J Q).Y.Obj t)
    (z : (L.target J Q).Z.Obj t) :
    (L.dstX s).degree t x+(L.dstY s).degree t y+(L.dstZ s).degree t z < L.span t := by
  have hx := xp_le (embed J L.inX t x.1) (L.b t)
  have hy := yp_le (embed J L.inX t y.1) y.2.2
  have hz := zp_le (embed J L.inX t z.1) z.2.2
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add hx hy) hz)
  change L.rate t + L.rate t + L.rate t < 3*L.rate t + 1
  omega

theorem embed_inj {U V : Band} {t : ℕ} (h : U.n t ≤ V.n t) :
    Injective (embed U V t) := by
  intro x y he
  have g := congrArg (V.code t) he
  simp only [embed,Band.code,Band.modulo,Equiv.apply_symm_apply,
    Nat.mod_eq_of_lt ((U.num t x).isLt.trans_le h),
    Nat.mod_eq_of_lt ((U.num t y).isLt.trans_le h)] at g
  exact (U.num t).injective (Fin.ext g)

theorem select (h : ∀ᶠ t in atTop, J.n t ≤ L.inX.n t) :
    Selected (L.source P) (L.target J Q) (L.dstX s) (L.dstY s) (L.dstZ s) L.rate := by
  filter_upwards [eventually_height h,s.diag,s.off] with p he hd ho
  let _ : NeZero (L.a p.t) := ⟨Nat.ne_of_gt (L.pa _)⟩
  let _ : NeZero (L.b p.t) := ⟨Nat.ne_of_gt (L.pb _)⟩
  let A : Sectors (J.Obj p.t) (P.form p) (Q.form p) :=
    ⟨fun i j => s.x p.t (i,j),fun i j => s.y p.t (i,j),fun i j => s.z p.t (i,j),hd,ho⟩
  let B : J.Obj p.t ↪ Digits (L.a p.t) (L.d p.t) := ⟨embed J L.inX p.t,embed_inj (U:=J) (V:=L.inX) (t:=p.t) he⟩
  intro x y z
  exact ⟨L.bounded s _ x y z,Weave.unshare (b:=L.b p.t) A B x y z⟩

end Lattice
end WLMI.Design
end

/-! # Separation and the repeated convolution in one generated substitution -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker
variable {P Q R S : Frame} {F G H L : Family}

open Nodes
variable {r : Bool} {J : Band}

namespace Lattice
variable (L : Lattice) (s : Region J P Q)

theorem room (r : Bool) (hf : ∀ᶠ t in atTop, J.n t ≤ L.inX.n t)
    (hg : ∀ᶠ t in atTop, (facing r Q).X.n t * (if r then J.n t else 1) ≤
      (facing r P).X.n t) :
    ∀ᶠ t in atTop, (facing r (L.target J Q)).X.n t ≤ (facing r (L.source P)).X.n t := by
  filter_upwards [hf,hg] with t hf hg
  cases r
  · change J.n t*(Q.X.n t*count Unit) ≤ P.X.n t*L.inX.n t
    change Q.X.n t*1 ≤ P.X.n t at hg
    rw [show count Unit = 1 from Fintype.card_unit,mul_comm]
    exact Nat.mul_le_mul hg hf
  · change J.n t*(Q.Y.n t*L.inY.n t) ≤ P.Y.n t*L.inY.n t
    change Q.Y.n t*J.n t ≤ P.Y.n t at hg
    rw [←mul_assoc,mul_comm (J.n t)]
    exact Nat.mul_le_mul_right _ hg

include s in
theorem parcel (r : Bool) (hf : ∀ᶠ t in atTop, J.n t ≤ L.inX.n t)
    (hg : ∀ᶠ t in atTop, (facing r Q).X.n t * (if r then J.n t else 1) ≤
      (facing r P).X.n t) :
    Moves (dd L.span * (family (facing r P) * dd L.inZ.n))
      (dd J.n * (family (facing r Q) * sh r L.inY.n)) := by
  have e := (L.select s hf).facing r L.span_poly L.positive L.rate_poly.expo
    (Eventually.of_forall L.enough) (L.room r hf hg)
  unfold target source at e
  rw [facing_box,facing_box,facing_box,facing_diag,
    dd_eq J (a:=J.n) (Eventually.of_forall fun _ => rfl),
    facing_shared r L.inY (a:=L.inY.n) (Eventually.of_forall fun _ => rfl)] at e
  exact ((Moves.id _).mul ((Moves.id _).mul (L.transform r))).chain e

end Lattice

theorem long_count {l : ℕ} (M N : Tri (Weave.R ℚ l)) (r : Bool) (t : ℕ) :
    (facing r (Frame.long (M.box N) (evalLocal l))).X.n t =
    (shape (orient r M)*shape (orient r N)).size ^ t := by
  cases r <;> rfl

open EqualLayer
variable {I : Type} [Fintype I] [Nonempty I] {φ : I → Bool} {M N : Shape ℤ} {b : ℕ}

theorem separate (L : Lattice) (hr : ∀ᶠ t in atTop, (count I ^ 2)^t ≤ L.inX.n t)
    (h : Split r φ M N b) :
    Moves (dd L.span * (powers M * dd L.inZ.n))
      (dd (blocks φ) * (powers N * sh r L.inY.n)) := by
  obtain ⟨S,P,Q,⟨s⟩,g,ht,hx⟩ := h b Nat.lt_two_pow_self.le ℚ
  have hf : ∀ᶠ t in atTop, (labels φ).n t ≤ L.inX.n t := by
    filter_upwards [hr] with t h
    exact (number_labels φ t).trans_le ((labels_hi φ t).trans h)
  have hg : ∀ᶠ t in atTop,
      (facing r (Frame.long (P.box Q) (evalLocal b))).X.n t * (if r then (labels φ).n t else 1)
        ≤ (facing r (Frame.long (EqualLayer.top S) (evalLocal b))).X.n t := by
    refine Eventually.of_forall fun t => ?_
    rw [long_count,EqualLayer.top,long_count,ht,lift_size,number_labels]
    apply le_trans _ (Nat.pow_le_pow_left hx t)
    rw [mul_pow]
    apply Nat.mul_le_mul_left
    cases r
    · simp
    · exact labels_hi ..
  have z := L.parcel (placement s) r hf hg
  rw [EqualLayer.top,facing_long,facing_long,ht,many_lift,
    show (labels φ).n = blocks φ from funext (number_labels φ)] at z
  have m := many_rel g
  rw [many_lift] at m
  exact ((Moves.id _).mul (m.mul (Moves.id _))).chain z

end WLMI.Design
end

/-! # Using an asymptotic mesh including the exceptional initial heights -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {I : Type} [Fintype I] [Nonempty I] {φ : I → Bool} {M N : Shape ℤ}
  {m c t : ℕ} {r : Bool}

theorem posify {a : ℕ → ℕ} (h : Poly a) : Poly (fun t => max 1 (a t)) :=
  ((Poly.const 1).add h).down (Eventually.of_forall fun _ => max_le (by omega) (by omega))

def tiles (G : Mesh m c r) : Lattice where
  a t := max 1 (G.a t)
  b t := max 1 (G.b t)
  d := G.k
  pa _ := le_max_left ..
  pb _ := le_max_left ..
  sa := posify G.aph
  sb := posify G.bph
  sd := G.kph
  exp := G.powers

theorem sh_same {a b : ℕ → ℕ} (r : Bool) (ha : Expo a) (pa : Pos a)
    (h : ∀ᶠ t in atTop, a t = b t) : sh r a = sh r b := by
  cases r
  · exact cc_same ha pa h
  · exact bb_same ha pa h

theorem launch (G : Mesh (count I ^ 2) c r) (h : Split r φ M N t) :
    Moves (dd (qGrid G) * (powers M * dd (nGrid G)))
      (dd (blocks φ) * (powers N * sh r (gains G))) := by
  have e : ∀ᶠ t in atTop, (tiles G).a t = G.a t ∧ (tiles G).b t = G.b t :=
    (G.ap.and G.bp).mono fun _ h => ⟨max_eq_right h.1,max_eq_right h.2⟩
  have p : ∀ᶠ t in atTop, (count I^2)^t ≤ (tiles G).inX.n t := by
    filter_upwards [e,G.room] with t e g
    change _ ≤ (tiles G).a t ^ G.k t
    rw [e.1]; exact g
  apply (separate (tiles G) p h).adjust
  · rw [dd_same G.qp.expo G.positive (b:=(tiles G).span) ?_,
      dd_same G.bill_exp G.bill_pos (b:=(tiles G).inZ.n) ?_]
    · filter_upwards [e] with t e
      change _ = ((tiles G).a t + (tiles G).b t)^G.k t
      rw [e.1,e.2]
    · filter_upwards [e] with t e
      change _ = width ((tiles G).a t) ((tiles G).b t) (G.k t)
      rw [e.1,e.2]
  · rw [sh_same r G.out_exp G.out_pos (b:=(tiles G).inY.n) ?_]
    filter_upwards [e] with t e
    change _ = ((tiles G).b t)^G.k t
    rw [e.2]

end WLMI.Design
end
