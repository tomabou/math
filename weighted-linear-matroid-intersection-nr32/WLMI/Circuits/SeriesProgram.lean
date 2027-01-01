import WLMI.Circuits.UniformStep

/-! # Changing the sizes of the elementary axes -/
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

def embed (U V : Band) : Route U V :=
  fun t x => V.modulo t (U.num t x).val

theorem embed_run (U V : Band) : Regular U V (embed U V) :=
  fun h => V.load h.nat

theorem embed_ok (h : ∀ᶠ p in stages, U.n p.t ≤ V.n p.t) :
    ∀ᶠ p in stages, ∀ x y, (delta (embed U V p.t x) (embed U V p.t y) : p.K) =
      delta x y := by
  filter_upwards [h] with p h
  have s : Injective (embed U V p.t) := by
    intro x y e
    have g := congrArg (fun z => (V.num p.t z).val) e
    simp only [embed,Band.modulo,Equiv.apply_symm_apply,
      Nat.mod_eq_of_lt ((U.num p.t x).isLt.trans_le h),
      Nat.mod_eq_of_lt ((U.num p.t y).isLt.trans_le h)] at g
    exact (U.num p.t).injective (Fin.ext g)
  exact fun _ _ => delta_inj (⟨_,s⟩ : U.Obj p.t ↪ V.Obj p.t) _ _

theorem Regular.id (U : Band) : Regular U U (fun _ x => x) := fun h => h

theorem inc (ha : Expo a) (hb : Expo b) (_pb : Pos b) (h : ∀ᶠ t in atTop, b t ≤ a t) :
    ∀ᶠ p in stages, (Band.numbers b).n p.t ≤ (Band.numbers a).n p.t := by
  rw [Band.numbers_n ha,Band.numbers_n hb]
  filter_upwards [eventually_height h] with p h
  exact max_le_max le_rfl h

theorem Moves.restrictA (ha : Expo a) (hb : Expo b) (pb : Pos b)
    (h : ∀ᶠ t in atTop, b t ≤ a t) :
    Moves (aa a) (aa b) := by
  have e := inc ha hb pb h
  apply Frame.Step.apply
  refine Frame.Step.pull (z:=fun _ i => i) (embed_run _ _) (embed_run _ _) (Regular.id .single) e ?_
  exact (embed_ok e).mono fun _ k x y _ => (k x y).symm

theorem Moves.restrictB (ha : Expo a) (hb : Expo b) (pb : Pos b)
    (h : ∀ᶠ t in atTop, b t ≤ a t) :
    Moves (bb a) (bb b) := (Moves.restrictA ha hb pb h).swap

theorem Moves.restrictC (ha : Expo a) (hb : Expo b) (pb : Pos b)
    (h : ∀ᶠ t in atTop, b t ≤ a t) :
    Moves (cc a) (cc b) := by
  have e := inc ha hb pb h
  apply Frame.Step.apply
  refine Frame.Step.pull (x:=fun _ i => i) (Regular.id .single) (embed_run _ _) (embed_run _ _)
    (Eventually.of_forall fun _ => le_rfl) ?_
  exact (embed_ok e).mono fun _ k _ y z => (k y z).symm

theorem Moves.restrictD (ha : Expo a) (hb : Expo b) (pb : Pos b)
    (h : ∀ᶠ t in atTop, b t ≤ a t) :
    Moves (dd a) (dd b) := by
  have e := inc ha hb pb h
  apply Frame.Step.apply
  refine Frame.Step.pull (embed_run _ _) (embed_run _ _) (embed_run _ _) e ?_
  exact (embed_ok e).mono fun _ k x y z => congrArg₂ (·*·) (k x y).symm (k x z).symm

theorem Moves.copy (a : ℕ → ℕ) : Moves (bb a*cc a) (dd a) := by
  let U := Band.numbers a
  change Frame.Step ((Frame.byAxis U).box (Frame.cx U)) (Frame.diag U)
  refine Frame.Step.pull (x:=fun _ i => (i,())) (y:=fun _ j => ((),j)) (z:=fun _ k => (k,k))
    (fun h => h.pair Rep.unit) (fun h => Rep.unit.pair h) (fun h => h.pair h)
    (Eventually.of_forall fun p => Nat.le_mul_of_pos_right _ (Band.single.nonzero p.t)) ?_
  refine Eventually.of_forall fun p i j k => ?_
  change delta (F:=p.K) i j * delta i k = delta i k * delta j k
  by_cases h : i = k
  · subst k; rw [delta_self,delta_symm j,mul_one,one_mul]
  · simp [delta_ne h]

theorem Moves.release (a : ℕ → ℕ) : Moves (dd a) (aa a) := by
  let U := Band.numbers a
  change Frame.Step (Frame.diag U) (Frame.az U)
  refine ⟨Eventually.of_forall fun _ => le_rfl,_,_,fun _ => Matrix.of fun _ _ => 1,
    Efficient.project (U:=U) (V:=U) (f:=fun _ i => i) (Regular.id U) (Eventually.of_forall fun _ => le_rfl),
    Entries.project (U:=U) (V:=U) (f:=fun _ i => i) (Regular.id U),fun _ _ => KG.one,?_⟩
  refine Eventually.of_forall fun p i j _ => ?_
  rw [diag_eval]
  change delta (F:=p.K) i j = ∑ t, delta t i * delta t j * 1
  simp_rw [mul_one]
  rw [delta_sum]

end WLMI.Design
end

/-! # Cancellation with uniformly generated coordinate changes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {l m n h t u v d : ℕ}
variable {f g p q b v₁ v₂ : ℕ → ℕ}
variable {U V W' : Shape ℤ}
variable {a b c : ℕ} {A₁ A₂ A₃ A₄ : Shape ℤ}

def Arrow (U V : Shape ℤ) := ∀ d : ℕ, 1 ≤ d →
  ∃ v a u, Pos v ∧ Expo v ∧ Pos a ∧ Poly a ∧ Pos u ∧ Tiny d u ∧
    Moves (powers U * hh v * dd a * cc u) (powers V * hh v)

theorem Arrow.direct (h : Moves (powers U) (powers V)) : Arrow U V := by
  intro d _
  refine ⟨_,_,_,Pos.const le_rfl,Expo.const _,Pos.const le_rfl,Poly.const _,
    Pos.const le_rfl,(Poly.const 1).tiny d,?_⟩
  simpa using h

theorem Arrow.id (U : Shape ℤ) : Arrow U U := direct (Moves.id _)

theorem Arrow.mul (f : Arrow A₁ A₂) (g : Arrow A₃ A₄) :
    Arrow (A₁*A₃) (A₂*A₄) := by
  intro d hd
  obtain ⟨v,a,u,hv,ev,ha,pa,hu,tu,h⟩ := f (2*d) (by omega)
  obtain ⟨w,b,t,hw,ew,hb,pb,ht,tt,k⟩ := g (2*d) (by omega)
  refine ⟨_,_,_,hv.mul hw,ev.mul ew,ha.mul hb,pa.mul pb,hu.mul ht,tu.mul tt,?_⟩
  rw [powers_mul,powers_mul,hh_mul ev ew hv hw,dd_mul pa.expo pb.expo ha hb,
    cc_mul (tu.expo (by omega)) (tt.expo (by omega)) hu ht]
  apply (h.mul k).adjust <;> ac_rfl

theorem Arrow.chain (f : Arrow A₁ A₂) (g : Arrow A₂ A₃) : Arrow A₁ A₃ := by
  intro d hd
  obtain ⟨v,a,u,hv,ev,ha,pa,hu,tu,h⟩ := f (2*d) (by omega)
  obtain ⟨w,b,t,hw,ew,hb,pb,ht,tt,k⟩ := g (2*d) (by omega)
  refine ⟨_,_,_,hv.mul hw,ev.mul ew,ha.mul hb,pa.mul pb,hu.mul ht,tu.mul tt,?_⟩
  rw [hh_mul ev ew hv hw,dd_mul pa.expo pb.expo ha hb,
    cc_mul (tu.expo (by omega)) (tt.expo (by omega)) hu ht]
  have h₁ := h.mul (Moves.id (hh w*dd b*cc t))
  have h₂ := k.mul (Moves.id (hh v))
  refine (h₁.adjust ?_ ?_).chain (h₂.adjust rfl ?_) <;> ac_rfl

theorem Arrow.swap (f : Arrow U V) : Arrow U.flip V.flip := by
  intro d hd
  obtain ⟨v,a,u,hv,ev,ha,pa,hu,tu,h⟩ := f d hd
  refine ⟨v,a,u,hv,ev,ha,pa,hu,tu,?_⟩
  simpa only [powers_flip,Family.flip_mul,flip_hh,flip_dd,flip_cc] using h.swap

theorem Arrow.pow (f : Arrow U V) (n : ℕ) : Arrow (U^n) (V^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Arrow.id _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul f

theorem Arrow.cancelH (ha : 1 ≤ a) (f : Arrow (U*H a) (V*H a)) : Arrow U V := by
  intro d hd
  obtain ⟨v,a',u,hv,ev,ha',pa,hu,tu,h⟩ := f d hd
  refine ⟨_,_,_,(Pos.grow ha).mul hv,(Expo.grow a).mul ev,ha',pa,hu,tu,?_⟩
  simpa only [powers_mul,powers_H ha,hh_mul (Expo.grow a) ev (Pos.grow ha) hv,mul_assoc] using h

theorem Arrow.cancelA (ha : 1 ≤ a) (f : Arrow (U*A a) (V*A a)) : Arrow U V := by
  apply Arrow.cancelH (a:=a) ha
  have h := f.mul (Arrow.id (D a*B a*C a))
  unfold H
  convert h using 1 <;> ac_rfl

theorem Arrow.cancelB (ha : 1 ≤ a) (f : Arrow (U*B a) (V*B a)) : Arrow U V := by
  apply Arrow.cancelH (a:=a) ha
  have h := f.mul (Arrow.id (D a*A a*C a))
  unfold H
  convert h using 1 <;> ac_rfl

theorem Arrow.cancelC (ha : 1 ≤ a) (f : Arrow (U*C a) (V*C a)) : Arrow U V := by
  apply Arrow.cancelH (a:=a) ha
  have h := f.mul (Arrow.id (D a*A a*B a))
  unfold H
  convert h using 1 <;> ac_rfl

end WLMI.Design
end

/-! # Replacing one digit at a time in a tensor transform -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset Matrix
open scoped Classical Kronecker
variable {K X Y Z I : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  {m n k d a b : ℕ}

theorem nz_group (g : X → Y → I) [Fintype I] (A : Matrix X Y K)
    (h : ∀ x y z, A x y ≠ 0 → A x z ≠ 0 → g x y = g x z → y = z) :
    nz A ≤ count X * count I := by
  refine le_trans (b:=∑ _ : X, count I) ?_ (by simp [count])
  apply sum_le_sum
  intro x _
  let F := univ.filter fun y => A x y ≠ 0
  have e : (∑ y, if A x y = 0 then 0 else 1) = #F := by
    simp only [F,← ite_not (A x _ = 0),←sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [e,←card_image_of_injOn (f:=g x) (by
    intro y hy z hz; exact h x y z (mem_filter.mp hy).2 (mem_filter.mp hz).2)]
  exact card_le_univ _

namespace Coordinate

def series (d : ℕ) (body : ℕ → Panel K) (last : Panel K) : Deck K :=
  ⟨d+1,fun i => if i<d then body (d-1-i) else last⟩

theorem zero (body : ℕ → Panel K) (last : Panel K) :
    series 0 body last = Deck.single last := by simp [series,Deck.single]

theorem succ (body : ℕ → Panel K) (last : Panel K) (k : ℕ) :
    series (k+1) body last =
      (Deck.single (body k)).join (series k body last) := by
  simp only [series,Deck.join,Deck.single]
  congr 1
  · omega
  · funext i
    by_cases h : i = 0
    · simp [h]
    simp only [show ¬ i < 1 by omega, ite_false,
      show i < k+1 ↔ i-1 < k by omega,show k+1-1-i=k-1-(i-1) by omega]

def slice (B : Matrix X X K) (d k : ℕ) : Matrix (Fin d → X) (Fin d → X) K :=
  Matrix.of fun x y => ∏ i, if i.val = k then B (x i) (y i) else delta (x i) (y i)

theorem unchanged {x y : Fin d → X} {B : Matrix X X K}
    (hn : slice B d k x y ≠ 0) (i : Fin d) (hi : i.val ≠ k) :
    x i = y i := by
  by_contra e
  apply hn
  exact prod_eq_zero (mem_univ i) (by simp [hi,delta_ne e])

theorem slice_nz (B : Matrix X X K) (hk : k < d) :
    nz (slice B d k) ≤ count (Fin d → X) * count X := by
  apply nz_group (fun _ y => y ⟨k,hk⟩)
  intro x y z hy hz e
  funext i
  by_cases hi : i.val = k
  · exact (show (⟨k,hk⟩ : Fin d) = i from Fin.ext hi.symm) ▸ e
  · exact (unchanged hy i hi).symm.trans (unchanged hz i hi)

variable (A : Matrix X Y K) (g : Y → X)

def prefixMap (d k : ℕ) : Matrix (Fin d → X) (Fin d → Y) K :=
  Matrix.of fun x y => ∏ i, if i.val < k then A (x i) (y i) else delta (x i) (g (y i))

theorem initial (d : ℕ) :
    prefixMap A g d 0 = project (fun y i => g (y i)) := by
  ext x y
  simp only [prefixMap,Nat.not_lt_zero,ite_false,project,of_apply]
  by_cases e : x = fun i => g (y i)
  · rw [e]; simp
  rw [delta_ne e]
  obtain ⟨i,h⟩ := not_forall.mp (mt funext e)
  exact prod_eq_zero (mem_univ i) (delta_ne h)

theorem final (d : ℕ) :
    prefixMap A g d d = Matrix.of fun x y => ∏ i, A (x i) (y i) := by
  ext x y; simp only [prefixMap,of_apply]; apply prod_congr rfl; intro i _; simp [i.isLt]

theorem insert (B : Matrix X X K) (h : ∀ x y, B x (g y) = A x y) (d k : ℕ) :
    slice B d k * prefixMap A g d k = prefixMap A g d (k+1) := by
  ext x y
  simp only [slice,prefixMap,Matrix.mul_apply,of_apply,←prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin d => X) (fun i z =>
    (if i.val = k then B (x i) z else delta (x i) z) *
    (if i.val < k then A z (y i) else delta z (g (y i))))]
  apply prod_congr rfl; intro i _
  by_cases hi : i.val = k
  · simp [hi,h]
  simp only [show i.val < k+1 ↔ i.val < k by omega]
  simp only [hi,ite_false]
  simp_rw [delta_symm (x i)]
  rw [delta_symm (g (y i))]
  exact delta_sum (fun z => if i.val < k then A z (y i) else delta z (g (y i))) _

end Coordinate
end WLMI.Design
end

/-! # A polynomial number of sparse layers for the tensor power -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset Matrix
open scoped Classical Kronecker
variable {K X Y Z I : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  {m n k d a b : ℕ}

namespace Coordinate
variable (A : Matrix X Y K) (g : Y → X) (B : Matrix X X K)
  (e : (Fin d → X) ≃ Fin m) (f : (Fin d → Y) ≃ Fin n)
  (L : ℕ → Panel K) (tail : Panel K)

theorem record (h : ∀ x y, B x (g y) = A x y)
    (rl : ∀ k, (L k).rows = m) (cl : ∀ k, (L k).cols = m)
    (el : ∀ k x y, (L k).data (e x).val (e y).val = slice B d k x y)
    (rt : tail.rows = m) (ct : tail.cols = n)
    (et : ∀ x y, tail.data (e x).val (f y).val = prefixMap A g d 0 x y)
    (hm : 1 ≤ m) (hn : n ≤ m) :
    Records e f (Matrix.of fun x y => ∏ i, A (x i) (y i)) (series d L tail) ∧
    (series d L tail).cost ≤ (4+d*(3+count X))*m := by
  have cm : count (Fin d → X) = m := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have cn : count (Fin d → Y) = n := (Fintype.card_congr f).trans (Fintype.card_fin _)
  rw [← final A g]
  suffices ∀ k ≤ d, Records e f (prefixMap A g d k) (series k L tail) ∧
      (series k L tail).cost ≤ (4+k*(3+count X))*m from this d le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [zero]
    refine ⟨.single rt ct et,?_⟩
    rw [Deck.cost_one,Panel.cost_eq rt ct et,initial,zero_mul,add_zero]
    have hz : nz (project (fun y : Fin d → Y => fun i => g (y i)) :
        Matrix (Fin d → X) (Fin d → Y) K) ≤ n :=
      (nz_col (fun y i => g (y i)) (fun _ _ h => delta_ne h)).trans_eq cn
    omega
  | succ k ih =>
    rw [succ,←insert A g B h]
    obtain ⟨ih,ip⟩ := ih (by omega)
    refine ⟨(Records.single (rl k) (cl k) (el k)).join ih,?_⟩
    rw [Deck.cost_join,Deck.cost_one,Panel.cost_eq (rl k) (cl k) (el k)]
    have hx := slice_nz B hk
    rw [cm] at hx
    apply le_trans (Nat.add_le_add (Nat.add_le_add_left hx _) ip)
    ring_nf; omega

end Coordinate
end WLMI.Design
end

/-! # Generating the encoder layers for a tensor power -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}
open Matrix
open scoped Kronecker
variable {s q : ∀ p : Stage, Deck p.K}
  {A : Mat U V} {B : Mat V W} {E : Mat W T}

namespace Coordinate

def repeated (L : ℕ → Mat U U) (F : Mat U V) (d : ℕ → ℕ) (p : Stage) :=
  series (d p.t) (fun k => panel (L k) p) (panel F p)

def ByIndex {U V : Band} (L : ℕ → Mat U V) :=
  ∀ {C : Scope} {i : C.Aux} {x : C.Item U} {y : C.Item V}, NatG C i →
    Rep C U x → Rep C V y → KG C (fun p w => L (i p w) p (x p w) (y p w))

theorem generate {L : ℕ → Mat U U} {F : Mat U V} (h : ByIndex L)
    (g : Entries F) (hd : Expo d) : Drawn (repeated L F d) := by
  constructor
  · exact NatG.add (NatG.slot hd) (NatG.const 1)
  · intro C i hi
    refine (NatG.slot U.size).change fun p w => ?_
    simp only [repeated,series]; split <;> rfl
  · intro C i hi
    refine (Gen.ite (hi.lt (NatG.slot hd)) (NatG.slot U.size)
      (NatG.slot V.size)).change fun p w => ?_
    simp only [repeated,series]; split <;> rfl
  · intro C i x y hi hx hy
    have j := ((NatG.slot hd).sub (NatG.const 1)).sub hi
    have v := h j (U.load hx) (U.load hy)
    have z := g (U.load hx) (V.load hy)
    refine (Gen.ite (hi.lt (NatG.slot hd)) v z).change fun p w => ?_
    simp only [repeated,series]; split <;> rfl

def extra (A : Mat U V) : Mat U U :=
  fun p => Matrix.of fun x y => A p x (V.modulo p.t (U.num p.t y).val)

theorem extra_run (h : Entries A) : Entries (extra A) :=
  fun x y => h x (V.load y.nat)

theorem extra_ok (A : Mat U V) (p : Stage) (h : V.n p.t ≤ U.n p.t) :
    ∀ x y, extra A p x (embed V U p.t y) = A p x y := by
  intro x y
  change A p x (V.modulo p.t (U.num p.t (U.modulo p.t (V.num p.t y).val)).val) = _
  have e : (U.num p.t (U.modulo p.t (V.num p.t y).val)).val = (V.num p.t y).val := by
    simp [Band.modulo,Nat.mod_eq_of_lt ((V.num p.t y).isLt.trans_le h)]
  rw [e,Band.mod_num]

variable (a : Expo (fun t => U.n t ^ d t)) (b : Expo (fun t => V.n t ^ d t))
def layers (A : Mat U V) (a : Expo (fun t => U.n t ^ d t)) :
    ℕ → Mat (U.word d a) (U.word d a) :=
  fun k p => slice (extra A p) (d p.t) k

def initialLayer (A : Mat U V) (a : Expo (fun t => U.n t ^ d t))
    (b : Expo (fun t => V.n t ^ d t)) : Mat (U.word d a) (V.word d b) :=
  fun p => prefixMap (A p) (embed V U p.t) (d p.t) 0

theorem by_digit (hd : Expo d) (ha : Entries A) : ByIndex (layers A a) := by
  intro C i x y hi hx hy
  let r : C.Aux := fun p _ => d p.t
  let j : ∀ p, (C.each r).D p → Fin (d p.t) := fun _ v => v.2
  have s := Rep.digit (i:=j) (C:=C.each r) (hx.each r) hd (NatG.index r)
  have t := Rep.digit (i:=j) (C:=C.each r) (hy.each r) hd (NatG.index r)
  unfold layers slice; simp only [of_apply]
  exact KG.prodFin (NatG.slot hd) (Fits.cap hd)
    (Gen.ite ((NatG.index r).eq (Gen.each hi r)) (extra_run ha s t) (KG.delta s t))

theorem by_initial (hd : Expo d) (A : Mat U V) : Entries (initialLayer A a b) := by
  unfold initialLayer; simp only [initial]
  refine Entries.project (U:=U.word d a) (V:=V.word d b) (f:=fun t y i => embed V U t (y i)) ?_
  intro C x hx
  let r : C.Aux := fun p _ => d p.t
  let j : ∀ p, (C.each r).D p → Fin (d p.t) := fun _ v => v.2
  exact Rep.word hd (embed_run _ _ (Rep.digit (i:=j) (hx.each r) hd (NatG.index r)))

end Coordinate

theorem Efficient.word {a : Expo (fun t => U.n t ^ d t)}
    {b : Expo (fun t => V.n t ^ d t)}
    (ha : Entries A) (hd : Poly d) (hu : Poly U.n)
    (h : ∀ᶠ p in stages, V.n p.t ≤ U.n p.t) :
    Efficient (U:=U.word d a) (V:=V.word d b)
      (fun p => Matrix.of fun x y => ∏ i, A p (x i) (y i)) := by
  have g := Coordinate.generate (Coordinate.by_digit a hd.expo ha)
    (Coordinate.by_initial a b hd.expo A) hd.expo
  refine ⟨_,_,g,(Poly.const 4).add (hd.mul ((Poly.const 3).add hu)),?_⟩
  filter_upwards [h] with p h
  have he := Coordinate.record (A p) (embed V U p.t) (Coordinate.extra A p)
    ((U.word d a).num p.t) ((V.word d b).num p.t)
    (fun k => panel (Coordinate.layers A a k) p) (panel (Coordinate.initialLayer A a b) p)
    (Coordinate.extra_ok A p h) (fun _ => rfl) (fun _ => rfl)
    (fun k => panel_ok (Coordinate.layers A a k) p)
    rfl rfl (panel_ok (Coordinate.initialLayer A a b) p)
    ((U.word d a).nonzero p.t) (Nat.pow_le_pow_left h _)
  rw [U.card] at he
  refine ⟨he.1,he.2,?_⟩
  change d p.t+1 ≤ 4+d p.t*(3+U.n p.t)
  rw [Nat.mul_add]; omega

end WLMI.Design
end
