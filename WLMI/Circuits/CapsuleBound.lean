import WLMI.ColorHeight.Lock
import WLMI.Circuits.UniformStep
import WLMI.Tensors.Tradeoff
import WLMI.Circuits.RibbonColor
import WLMI.Circuits.RecipeCorrect
import WLMI.Circuits.AuditValid

/-! # A product tensor on numbered bands -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {a b c : ℕ → ℕ}

abbrev Frame.product (U V W : Band) : Frame :=
  ⟨U ⊠ᵦ V,V ⊠ᵦ W,U ⊠ᵦ W,fun _ x y z => delta x.2 y.1 * delta (x.1,y.2) z⟩

theorem product_eq (U V W : Band)
    (hu : ∀ᶠ t in atTop, U.n t = a t)
    (hv : ∀ᶠ t in atTop, V.n t = b t)
    (hw : ∀ᶠ t in atTop, W.n t = c t) :
    family (Frame.product U V W) = bb a * aa b * cc c := by
  rw [←bb_eq U hu,←aa_eq V hv,←cc_eq W hw,←Family.box,←Family.box]
  let x (t : ℕ) : (U.Obj t × V.Obj t) ≃ (U.Obj t × V.Obj t) × Unit :=
    ⟨fun i => (i,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩
  let y (t : ℕ) : V.Obj t × W.Obj t ≃ (Unit × V.Obj t) × W.Obj t :=
    ⟨fun i => (((),i.1),i.2),fun i => (i.1.2,i.2),fun _ => rfl,fun _ => rfl⟩
  let z (t : ℕ) : U.Obj t × W.Obj t ≃ (U.Obj t × Unit) × W.Obj t :=
    ⟨fun i => ((i.1,()),i.2),fun i => (i.1.1,i.2),fun _ => rfl,fun _ => rfl⟩
  apply same
  refine ⟨.ofEquiv x (fun h => h.pair Rep.unit),
    .ofEquiv y (fun h => (Rep.unit.pair h.fst).pair h.snd),
    .ofEquiv z (fun h => (h.fst.pair Rep.unit).pair h.snd),?_⟩
  refine Eventually.of_forall fun p i j k => ?_
  change (delta i.2 j.1 : p.K) * delta (i.1,j.2) k = delta i.1 k.1*delta i.2 j.1*delta j.2 k.2
  rw [delta_pair]; dsimp; ac_rfl

end WLMI.Design
end

/-! # The five-summand local map, repeated one coordinate at a time -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Weave.Aux
variable {C D : Scope} {n m d a b : ℕ} {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

namespace Ribbon
variable {G : Ribbon} {x y : C.Item G.bits} {j : C.Item G.mid}
  {i : ∀ p, C.D p → Fin (G.n p.t)}

open Matrix

abbrev localFive : Frame :=
  ⟨.std Line,.std Leg,.std Face,fun _ i j k => (entry i j k : ℤ)⟩

abbrev intMatrix (a : A → B → ℤ) : Mat (.std A) (.std B) :=
  fun _ => Matrix.of fun i j => (a i j : ℤ)

theorem smallMatrix (a : A → B → ℤ) (h : ∀ i j, a i j = 0 ∨ a i j = 1 ∨ a i j = -1) :
    Entries (intMatrix a) := by
  intro C x y hx hy
  refine hx.select (X:=.field) (fun i _ w => (a i (y _ w) : ℤ)) ?_
  intro i
  refine hy.select (X:=.field) (fun j _ _ => (a i j : ℤ)) ?_
  intro j
  rcases h i j with e|e|e
  · exact KG.zero.change fun _ _ => by simp [e]
  · exact KG.one.change fun _ _ => by simp [e]
  · exact (KG.zero.sub KG.one).change fun _ _ => by simp [e]

variable (G : Ribbon)
abbrev stack : Frame := ⟨G.words Line,G.words Leg,G.words Face,fun p i j k =>
   ∏ r, (entry (i r) (j r) (k r) : p.K)⟩

theorem many_five : Moves (dd (fun t => 5^G.n t)) (family G.stack) := by
  let U := Band.std (Fin 5)
  have hp : Short (Frame.diag U) G.n := ⟨G.long _,G.long _,G.long _⟩
  have hq : Short localFive G.n := ⟨G.long _,G.long _,G.long _⟩
  have hw : ((Frame.diag U).words G.n hp).Step (localFive.words G.n hq) := by
    refine repeat_step hp hq G.pn (Poly.const _) (smallMatrix xx small_x)
      (smallMatrix yy small_y) (smallMatrix zz small_z) ?_ ?_
    · exact Eventually.of_forall fun p => by
        change count Line ≤ count (Fin 5)
        simp [count,Line]
    · refine Eventually.of_forall fun p => ?_
      exact Tri.Maps.diag (five_sum (F:=p.K))
  have e : family ((Frame.diag U).words G.n hp) = family (Frame.diag (G.words (Fin 5))) := by
    apply same
    refine ⟨.refl _,.refl _,.refl _,Eventually.of_forall fun p x y z => ?_⟩
    change (∏ i, (delta (x i) (y i) : p.K)*delta (x i) (z i)) = delta x y * delta x z
    rw [prod_mul_distrib,all_delta,all_delta]
  rw [← dd_eq (G.words (Fin 5)) (Eventually.of_forall fun t => by
    change count (Fin 5) ^ G.n t = _
    rw [count,Fintype.card_fin]),←e]
  exact hw.apply

end Ribbon
end WLMI.Design
end

/-! # Generated extraction of all matrix entries from the support coloring -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Weave.Aux
variable {C D : Scope} {n m d a b : ℕ} {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

namespace Ribbon
variable {G : Ribbon} {x y : C.Item G.bits} {j : C.Item G.mid}
  {i : ∀ p, C.D p → Fin (G.n p.t)}

variable (G : Ribbon)

def leftMap : Route (G.rows ⊠ᵦ G.mid) (G.words Line) := fun t x i =>
  (atJ x.2 i).map fun u => (u,spot (G.inside.seek G.rows t x.2.1 x.1) i)

def rightMap : Route (G.mid ⊠ᵦ G.cols) (G.words Leg) := fun t y i =>
  (atJ y.1 i,spot (G.outside.seek G.cols t y.1.1 y.2) i)

def readout : Mat (G.words Face) (G.rows ⊠ᵦ G.cols) := fun p => Matrix.of fun z k =>
  if #(lit fun i => (z i).2) = G.b p.t then
    delta (G.inside.label G.rows p.t (lit fun i => (z i).1),
      G.outside.label G.cols p.t (lit fun i => (z i).2)) k
  else 0

theorem left_ok : Regular (G.rows ⊠ᵦ G.mid) (G.words Line) G.leftMap := by
  intro C x hx
  have h := signs hx.snd
  have g := word (G.inside.seek_gen (midSet hx.snd) hx.fst)
  let n : C.Aux := fun p _ => G.n p.t
  let k : ∀ p, (C.each n).D p → Fin (G.n p.t) := fun _ v => v.2
  have u := digit (G:=G) (i:=k) (h.each n) (NatG.index _)
  have v := digit (G:=G) (i:=k) (g.each n) (NatG.index _)
  exact Rep.word G.pn.expo ((u.link v).map fun a => a.1.map fun b => (b,a.2))

theorem right_ok : Regular (G.mid ⊠ᵦ G.cols) (G.words Leg) G.rightMap := by
  intro C y hy
  have h := signs hy.fst
  have g := word (G.outside.seek_gen (midSet hy.fst) hy.snd)
  let n : C.Aux := fun p _ => G.n p.t
  let k : ∀ p, (C.each n).D p → Fin (G.n p.t) := fun _ v => v.2
  have u := digit (G:=G) (i:=k) (h.each n) (NatG.index _)
  have v := digit (G:=G) (i:=k) (g.each n) (NatG.index _)
  exact Rep.word G.pn.expo (u.link v)

theorem readout_ok : Entries G.readout := by
  intro C z k hz hk
  have w := support (map hz Prod.fst)
  have u := support (map hz Prod.snd)
  have v := (G.inside.label_gen G.rows w).pair (G.outside.label_gen G.cols u)
  exact Gen.ite ((size u).eq (NatG.slot G.pb)) (KG.delta v hk) KG.zero

theorem extract (h : ∀ᶠ t in atTop, G.Ready t ∧ G.a t * inner (G.n t) (G.m t) ≤ 5^(G.n t)) :
    G.stack.Step (Frame.product G.rows G.mid G.cols) := by
  have hl : ∀ᶠ p in stages, (G.rows ⊠ᵦ G.mid).n p.t ≤ (G.words Line).n p.t := by
    filter_upwards [eventually_height h] with p e
    change G.a _ * G.mid.n p.t ≤ count Line ^ G.n p.t
    rw [G.mid_count,show count Line = 5 by simp [count,Line]]
    exact e.2
  refine ⟨hl,_,_,G.readout,Efficient.project G.left_ok hl,Entries.project G.right_ok,
    G.readout_ok,?_⟩
  filter_upwards [eventually_height h] with p e
  let : NeZero (G.a p.t) := ⟨Nat.ne_of_gt (G.ac p.t)⟩
  let : NeZero (G.c p.t) := ⟨Nat.ne_of_gt (G.cc p.t)⟩
  let : Nonempty (Midpoint (G.n p.t) (G.m p.t)) := G.mid_pos p.t
  exact (paint e.1).draw (F:=p.K)

theorem auxiliary (h : ∀ᶠ t in atTop, G.Ready t ∧ G.a t * inner (G.n t) (G.m t) ≤ 5^(G.n t)) :
    Moves (dd (fun t => 5^G.n t)) (bb G.a * aa (fun t => inner (G.n t) (G.m t)) * Design.cc G.c) := by
  rw [← product_eq G.rows G.mid G.cols (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall G.mid_count) (Eventually.of_forall fun _ => rfl)]
  exact G.many_five.chain (G.extract h).apply

end Ribbon
end WLMI.Design
end

/-! # Supply of rectangular maps by conditional expectations -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

namespace Primer
open Weave.Aux
theorem supply {g : ℕ} (hg : 1 ≤ g) :
    ∃ x y r p : ℕ → ℕ, Pos x ∧ Pos y ∧ Pos r ∧ Expo x ∧ Expo y ∧ Expo r ∧ Poly p ∧
    (∀ᶠ n in atTop, r n ≤ p n * (x n*y n) ∧ x n*y n ≤ r n ∧ x n ≤ 2^(120*(g*n)) ∧ y n ≤ 2^(120*(g*n))) ∧
    Moves (dd r) (bb x * aa y * cc (fun n => 2^(2*(g*n)))) := by
  let x := fun n => wide (g*n)
  let y := fun n => other (g*n)
  let r := fun n => rank (g*n)
  have h := abundant hg
  have hx : Pos x := h.mono (fun _ e => (fixed_bounds e).1)
  have hy : Pos y := h.mono (fun _ e => (fixed_bounds e).2.1)
  have hl : ∀ᶠ n in atTop, x n*y n ≤ r n := h.mono fun _ e => (fixed_bounds e).2.2.1
  have hxl : ∀ᶠ n in atTop, x n ≤ r n := by
    filter_upwards [hl,hy] with n k y
    exact le_trans (Nat.le_mul_of_pos_right _ y) k
  have hyl : ∀ᶠ n in atTop, y n ≤ r n := by
    filter_upwards [hl,hx] with n k x
    exact le_trans (Nat.le_mul_of_pos_left _ x) k
  have he : Expo r := by
    dsimp [r,rank]; simp only [← mul_assoc]; exact Expo.rate _ _
  have uv := (Poly.const 5).mul ((Poly.const 8).mul ((Poly.const g).mul Poly.nat))
  have ep : Poly (fun n => Aux.toll (g*n)) := (uv.add (Poly.const 1)).mul
    ((Poly.const 2).mul (((Poly.const 2).mul uv).add (Poly.const 1)))
  refine ⟨x,y,r,_,hx,hy,Eventually.of_forall (fun _ => Nat.one_le_pow _ _ (by decide)),
    he.down hxl,he.down hyl,he,ep,?_,?_⟩
  · filter_upwards [h,hxl,hyl] with n e u v
    exact ⟨(fixed_bounds e).2.2.2,(fixed_bounds e).2.2.1,u.trans (high _),v.trans (high _)⟩
  · have hm : Expo (fun t => max 1 (x t)) :=
      ((Expo.const 1).add (he.down hxl)).down (Eventually.of_forall fun _ => max_le (by omega) (by omega))
    let G : Ribbon := {
      n := fun n => 5*(8*(g*n)), m := fun n => 4*(8*(g*n))
      b := fun n => 4*(g*n), a := fun n => max 1 (x n), c := fun n => 2^(2*(g*n))
      long := fun k => by simp only [← mul_assoc]; exact Expo.rate _ _
      pn := uv
      pm := ((Poly.const 4).mul ((Poly.const 8).mul ((Poly.const g).mul Poly.nat))).expo
      pb := ((Poly.const 4).mul ((Poly.const g).mul Poly.nat)).expo
      pa := hm
      pc := by simp only [← mul_assoc]; exact Expo.rate _ _
      ac := fun _ => le_max_left ..
      cc := fun _ => Nat.one_le_pow _ _ (by decide)
      sub := fun _ => by omega }
    have eq : bb x = bb G.a := bb_same (he.down hxl) hx
      (hx.mono fun _ hh => (max_eq_right hh).symm)
    rw [eq]
    apply G.auxiliary
    filter_upwards [h,hx,hl] with t e hx hl
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · change max 1 (x t) ≤ 2^(5*(8*(g*t)))
      rw [max_eq_right hx]
      exact (rows_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · change 2^(2*(g*t)) ≤ 2^(5*(8*(g*t)))
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · change max 1 (x t) * (2*(5*(8*(g*t)))+1) ≤ 2^(4*(8*(g*t)))
      rw [max_eq_right hx]
      exact rows_mul _ _
    · change 2^(2*(g*t)) * (2*(5*(8*(g*t)))+1) ≤
        (5*(8*(g*t))-4*(8*(g*t))).choose (4*(g*t))
      rw [show 5*(8*(g*t))-4*(8*(g*t))=8*(g*t) by omega]
      exact Aux.space e
    · change max 1 (x t) * y t ≤ r t
      rw [max_eq_right hx]
      exact hl

end Primer
end WLMI.Design
end

/-! # Achievable rates with generated sparse encoders -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {a b c : ℕ}

structure Core (a b c : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  r : ℕ → ℕ
  loss : ℕ → ℕ
  pay : Poly loss
  move : Moves (dd r) (bb x * aa y * cc (fun n => 2^(c*n)))
  good : ∀ᶠ n in atTop,
    2^(c*n) ≤ x n ∧ 2^(c*n) ≤ y n ∧ x n ≤ 2^(a*n) ∧ y n ≤ 2^(b*n) ∧
    x n*y n ≤ r n ∧ r n ≤ loss n*(x n*y n)

theorem produce {x y : ℕ} (hx : 2^c ≤ x) (hy : 2^c ≤ y)
    (hx' : x ≤ 2^a) (hy' : y ≤ 2^b)
    (h : Arrow (D (x*y)) (B x*A y*C (2^c))) :
    ∃ d : ℕ, 1 ≤ d ∧ Nonempty (Core ((a+122)*d) ((b+122)*d) (c*d)) := by
  have xp := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans hx
  have yp := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans hy
  obtain ⟨d,v,a₀,u,hd,hv,ev,ha,ea,hu,eu,huv,g⟩ := Boost h
  obtain ⟨j,k,r,p,hj,hk,hr,ej,ek,er,ep,hp,s⟩ := Primer.supply hd
  have ez : Expo (fun n => 2^(2*(d*n))) := by simp only [← mul_assoc]; exact Expo.rate _ _
  have hh : ∀ᶠ n in atTop, u n*v n ≤ 2^(2*(d*n)) := by
    filter_upwards [huv] with n f
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul f.2 f.1
  have m := spend_dims xp yp (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)) hv ev hu eu ha ea.expo
    hj ej hk ek hr er ez g s hh
  have mm : Moves (dd (source x y d a₀ v r))
      (bb (top x d v j)*aa (bottom y d v k)*cc (fun i => 2^(c*d*i))) := by
    have hw : (fun i => 2^(c*d*i)) = (fun i => (2^c)^(d*i)) := by
      funext i; rw [mul_assoc c d i,pow_mul 2 c]
    rw [hw]; exact m
  refine ⟨d,hd,⟨_,_,_,_,ea.mul ep,mm,?_⟩⟩
  filter_upwards [hv,ha,hj,hk,hp,huv] with i hv ha hj hk hp tf
  have hl₁ : (2^c)^(d*i) ≤ top x d v j i :=
    ((Nat.pow_le_pow_left hx _).trans (Nat.le_mul_of_pos_right _ hv)).trans
      (Nat.le_mul_of_pos_right _ hj)
  have hl₂ : (2^c)^(d*i) ≤ bottom y d v k i :=
    ((Nat.pow_le_pow_left hy _).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hv hv))).trans
      (Nat.le_mul_of_pos_right _ hk)
  have sg : top x d v j i * bottom y d v k i ≤ source x y d a₀ v r i := by
    unfold top bottom source
    rw [mul_pow,pow_succ,pow_two]
    refine le_trans (b:=(x^(d*i)*y^(d*i))*(v i*v i*v i)*(j i*k i)) (le_of_eq (by ac_rfl)) ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ha)) hp.2.1
  rw [mul_assoc c d,pow_mul 2 c] -- normalize the width
  refine ⟨hl₁,hl₂,?_,?_,sg,source_bound hp.1⟩
  · apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hx' _) tf.1) hp.2.2.1).trans
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by ring_nf; omega)
  · apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hy' _)
      (Nat.mul_le_mul tf.1 tf.1)) hp.2.2.2).trans
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by ring_nf; omega)

theorem tune {p : ℕ} (hp : 5000 ≤ p) :
    ∃ a b c : ℕ, Rates a b c ∧ Nonempty (Core a b c) := by
  let j := 2^p-1
  let s := 2*(j*15+1)
  have he : j+1=2^p := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hu : s ≤ 2^(p+5) := by
    unfold s
    rw [pow_add,← he]; omega
  have hl : 2^p ≤ s := by unfold s; omega
  have h := Cycle.schedule (t:=7) (r:=8) (by decide) (by decide) j
  change Arrow (D (s^240*s^210)) (B (s^240)*A (s^210)*C ((j+1)^112)) at h
  rw [he,← pow_mul] at h
  have hlo : 2^(p*112) ≤ s^112 := by rw [pow_mul]; exact Nat.pow_le_pow_left hl _
  have hz : 0 < s := (show 0 < 2^p by positivity).trans_le hl
  obtain ⟨d,hd,f⟩ := produce (a:=(p+5)*240) (b:=(p+5)*210)
    (hlo.trans (Nat.pow_le_pow_right hz (by decide)))
    (hlo.trans (Nat.pow_le_pow_right hz (by decide)))
    (by rw [pow_mul]; exact Nat.pow_le_pow_left hu _)
    (by rw [pow_mul]; exact Nat.pow_le_pow_left hu _) h
  exact ⟨_,_,_,rates hp hd,f⟩

theorem tradeoff : ∃ a b c : ℕ, Rates a b c ∧ Nonempty (Core a b c) :=
  tune (le_refl _)

end WLMI.Design
end

/-! # Choosing ordinary finite coordinates for the exact small product -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {a b c t E : ℕ}

structure Extent where
  len : ℕ → ℕ
  size : Expo len
  pos : ∀ i, 1 ≤ len i

abbrev Extent.band (e : Extent) := Band.fin e.size e.pos

def Extent.pad {f : ℕ → ℕ} (he : Expo f) : Extent where
  len t := max 1 (f t)
  size := ((Expo.const 1).add he).down (Eventually.of_forall fun _ => max_le (by omega) (by omega))
  pos _ := le_max_left ..

def Extent.thin (c : ℕ) : Extent :=
  ⟨fun n => 2^(c*n),Expo.rate 2 c,fun _ => Nat.one_le_pow _ _ (by decide)⟩

structure Capsule (a b c : ℕ) where
  x : Extent
  y : Extent
  r : Extent
  loss : ℕ → ℕ
  pay : Poly loss
  step : (Frame.diag r.band).Step
    (Frame.product x.band y.band (Extent.thin c).band)
  good : ∀ᶠ n in atTop,
    2^(c*n) ≤ x.len n ∧ 2^(c*n) ≤ y.len n ∧ x.len n ≤ 2^(a*n) ∧ y.len n ≤ 2^(b*n) ∧
    x.len n*y.len n ≤ r.len n ∧ r.len n ≤ loss n*(x.len n*y.len n)

theorem Core.capsule (T : Core a b c) : Nonempty (Capsule a b c) := by
  have hx := (Expo.rate 2 a).down (g:=T.x) (T.good.mono fun _ g => g.2.2.1)
  have hy := (Expo.rate 2 b).down (g:=T.y) (T.good.mono fun _ g => g.2.2.2.1)
  have hr : Expo T.r := (T.pay.expo.mul (hx.mul hy)).down (T.good.mono fun _ g => g.2.2.2.2.2)
  let X := Extent.pad hx
  let Y := Extent.pad hy
  let R := Extent.pad hr
  have h : ∀ᶠ t in atTop, X.len t = T.x t ∧ Y.len t = T.y t ∧ R.len t = T.r t := by
    filter_upwards [T.good] with t g
    have u := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans g.1
    have v := (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans g.2.1
    exact ⟨max_eq_right u,max_eq_right v,max_eq_right ((Nat.mul_pos u v).trans_le g.2.2.2.2.1)⟩
  refine ⟨X,Y,R,T.loss,T.pay,?_,?_⟩
  · apply Moves.step
    rw [dd_eq R.band (a:=T.r) (h.mono fun _ r => r.2.2),
      product_eq X.band Y.band (Extent.thin c).band (a:=T.x) (b:=T.y) (c:=fun t => 2^(c*t))
        (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.1) (Eventually.of_forall fun _ => rfl)]
    exact T.move
  · filter_upwards [T.good,h] with t g h
    rw [h.1,h.2.1,h.2.2]
    exact g

variable {U V W R : Extent} {p : Stage}
  {A : Mat R.band (U.band ⊠ᵦ V.band)}
  {B : Mat R.band (V.band ⊠ᵦ W.band)}
  {Z : Mat R.band (U.band ⊠ᵦ W.band)}

theorem describes (A : Mat R.band (U.band ⊠ᵦ V.band)) (p : Stage) :
    Describes (panel A p) (A p) :=
  ⟨rfl,rfl,panel_ok A p⟩

theorem exact_maps (h : ((Frame.diag R.band).form p).Maps
    ((Frame.product U.band V.band W.band).form p) (A p) (B p) (Z p)) :
    Exact (A p) (B p) (Z p) := by
  intro i j j' k i' k'
  have g := h (i,j) (j',k) (i',k')
  let : Nonempty (Fin (R.len p.t)) := R.band.pos p.t
  change (delta j j' : p.K) * delta (i,k) (i',k') =
    (Weave.diagonal (Fin (R.len p.t)) : Tri p.K).eval (fun v => A p v (i,j)) (fun v => B p v (j',k))
      (fun v => Z p v (i',k')) at g
  rw [diag_eval,delta_pair] at g
  rw [mul_assoc]
  exact g

end WLMI.Design
end

/-! # A field-independent small product generator -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

open Matrix
variable {a b c t E : ℕ}

def limits (a b c E t : ℕ) : Limits := (2^(a*t),2^(b*t),2^(c*t),t^E,t^E)

variable (T : Capsule a b c) {e : ℕ → ℕ}

def Capsule.width (e : ℕ → ℕ) (t : ℕ) := (e t+1)*T.r.len t

theorem Capsule.room (h : Poly e) :
    Expo (T.width e) ∧ ∃ E : ℕ, ∀ᶠ p in stages,
        e p.t ≤ p.t^E ∧ FitsBox (T.x.len p.t) (T.y.len p.t) (T.width e p.t) p.N
          (limits a b c E p.t) := by
  have hs := h.add (Poly.const 1)
  have hm : Expo (T.width e) := hs.expo.mul T.r.size
  obtain ⟨E,hE⟩ := h.add (hs.mul T.pay)
  refine ⟨hm,E,?_⟩
  filter_upwards [eventually_height T.good,eventually_height hE,space hm,space (Poly.nat.pow E).expo]
    with p g r h w
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆⟩ := g
  change e p.t + (e p.t+1)*T.loss p.t ≤ p.t^E at r
  have st : T.x.len p.t * T.y.len p.t ≤ T.width e p.t :=
    f₅.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine ⟨(Nat.le_add_right ..).trans r,Nat.one_le_pow _ _ (by decide),f₁,f₂,f₃,f₄,st,
    ?_,(Nat.mul_le_mul_left _ f₂).trans st,?_,h.le,w.le⟩
  · exact (Nat.mul_le_mul_left _ f₁).trans ((mul_comm _ _).le.trans st)
  · refine (Nat.mul_le_mul_left (e p.t+1) f₆).trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans r)

include T in
theorem Capsule.candidates :
    ∃ (E : ℕ) (f : Expr settings recipe), ColorHeight.Controlled f ∧ ∀ᶠ p in stages,
      Valid p.pos (limits a b c E p.t) (f.on p (limits a b c E p.t)) := by
  obtain ⟨_,A,B,Z,⟨s,e,hs,hp,hq⟩,hb,hz,h⟩ := T.step
  obtain ⟨he,E,hE⟩ := T.room hp
  obtain ⟨f,cf,hf⟩ := generate (C:=Scope.id settings) (V:=T.r.band)
    (W:=T.y.band ⊠ᵦ (Extent.thin c).band) (T:=T.x.band ⊠ᵦ (Extent.thin c).band)
    (B:=B) (E:=Z) T.x.size T.y.size he hs hb hz
  refine ⟨E,f,cf,?_⟩
  filter_upwards [hf,hE,hq,h] with p w g r h
  have v : f.on p (limits a b c E p.t) =
      compile (T.x.len p.t) (T.y.len p.t) (T.width e p.t) (s p) (panel B p) (panel Z p) p.N :=
    w (limits a b c E p.t)
  erw [v]
  refine accepted p.pos g.2 (exact_maps (U:=T.x) (V:=T.y) (W:=Extent.thin c) (R:=T.r)
    (A:=A) (B:=B) (Z:=Z) h) r.1 ?_ (r.2.2.trans g.1) (describes B p) (describes Z p)
  exact r.2.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

def Stage.site (p : Stage) : Site := ⟨p.letters.w,p.N,p.pos⟩

include T in
theorem Capsule.builder :
    ∃ (E : ℕ) (f : Expr settings recipe), ColorHeight.Controlled f ∧ ∀ᶠ p in stages, ∀ w,
      Valid p.pos (limits a b c E p.t)
        (f.eval p.pos p.seed w (limits a b c E p.t)) := by
  obtain ⟨E,g,cg,hg⟩ := T.candidates
  obtain ⟨checker,cc,hc⟩ := Auditor.code
  obtain ⟨f,cf,hf⟩ := cg.lock cc hc
  exact ⟨E,f,cf,hg.mono fun p h w => hf p.site p.seed w (limits a b c E p.t) p.t h⟩

end WLMI.Design
end
