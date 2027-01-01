import WLMI.NumberHeight.Labels
import WLMI.Circuits.GenAggregate
import WLMI.Tensors.ColorSweep

/-! # Bounded quantification, search and selection -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

open Spectrum
variable {n : C.Aux}

theorem Test.allFin {P : ∀ p x, Fin (n p x) → Prop} (h : NatG C n) (s : Fits C n)
    (hp : Test (C.each n) (fun p i => P p i.1 i.2)) :
    Test C (fun p x => ∀ i, P p x i) := by
  have g := NatG.sumFin (f:=fun p x i => if P p x i then 0 else 1) h s
    (Gen.ite hp (NatG.const 0) (NatG.const 1))
  exact (NatG.eq g (NatG.const 0)).change fun p x => by
    simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

theorem Test.all {P : ∀ p, C.D p → ℕ → Prop} (h : NatG C n) (s : Fits C n)
    (hp : Test (C.each n) (fun p i => P p i.1 i.2.val)) :
    Test C (fun p x => ∀ i ∈ range (n p x), P p x i) := by
  refine (allFin (P:=fun p x i => P p x i.val) h s hp).change ?_
  simp [Fin.forall_iff]

theorem Test.pull (hp : Test C P) (g : ∀ p, D.D p → C.D p)
    (hg : Gen D C.A (fun p x => C.val p (g p x))) :
    Test D (fun p x => P p (g p x)) := Gen.pull hp g hg

theorem Gen.classicalIf {P : ∀ p, C.D p → Prop} {a b : C.Data X}
    (ht : Test C P) (ha : Gen C X a) (hb : Gen C X b) :
    Gen C X (fun p x => @_root_.ite _ (P p x) (Classical.propDecidable _) (a p x) (b p x)) :=
  (Gen.cond ht ha hb).change fun _ _ => by simp

theorem NatG.first {P : ∀ p, C.D p → ℕ → Prop} (h : NatG C n) (s : Fits C n)
    (hp : Test (C.each n) (fun p i => P p i.1 i.2.val)) :
    NatG C (fun p x => Spectrum.first (n p x) (P p x)) := by
  unfold Spectrum.first
  apply NatG.sum h s
  refine Gen.classicalIf (Test.all ((NatG.index n).add (NatG.const 1)) s.succIndex ?_) (NatG.const 1) (NatG.const 0)
  let D := (C.each n).each (fun _ i => i.2.val+1)
  let j : ∀ p, D.D p → (C.each n).D p :=
    fun _ i => ⟨i.1.1,⟨i.2.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.2.isLt) i.1.2.isLt⟩⟩
  exact hp.not.pull (D:=D) j ((Gen.here D).fst.fst.pair (Gen.here D).snd)

theorem NatG.best {f : ∀ p, C.D p → ℕ → ℝ} (h : NatG C n) (s : Fits C n)
    (hf : RlG (C.each n) (fun p i => f p i.1 i.2.val)) :
    NatG C (fun p x => Spectrum.best (n p x) (f p x)) := by
  unfold Spectrum.best
  refine NatG.first h s (Test.all (Gen.each h n) (s.each n) ?_)
  let D := (C.each n).each (fun p i => n p i.1)
  let j : ∀ p, D.D p → (C.each n).D p := fun _ i => ⟨i.1.1,i.2⟩
  exact RlG.le (Gen.each hf _) (hf.pull (D:=D) j ((Gen.here D).fst.fst.pair (Gen.here D).snd))

end WLMI.Design
end

/-! # Tables on a prefix, with explicit padding -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

abbrev Scope.Vec (C : Scope) (m : ℕ → ℕ) (Y : Ty) :=
  ∀ p, C.D p → Fin (m p.t) → Y.atStage p

abbrev VecG (C : Scope) (m : ℕ → ℕ) (Y : Ty) (a : C.Vec m Y) :=
  Gen (C.each (fun p _ => m p.t)) Y (fun p i => a p i.1 i.2)

variable {m : ℕ → ℕ} {a : C.Vec m Y} {n : C.Aux} {f : C.Trace X}

theorem VecG.cell {i : ∀ p, C.D p → Fin (m p.t)} (ha : VecG C m Y a)
    (hi : NatG C (fun p x => (i p x).val)) :
    Gen C Y (fun p x => a p x (i p x)) :=
  ha.pull (D:=C) (fun p x => ⟨x,i p x⟩) ((Gen.here C).pair hi)

theorem VecG.pull (ha : VecG C m Y a) (g : ∀ p, D.D p → C.D p)
    (hg : Gen D C.A (fun p x => C.val p (g p x))) :
    VecG D m Y (fun p x => a p (g p x)) :=
  Gen.pull ha (D:=D.each (fun p _ => m p.t)) (fun p x => ⟨g p x.1,x.2⟩)
    (Gen.pair (hg.each _) (NatG.index _))

theorem VecG.each (ha : VecG C m Y a) (n : C.Aux) :
    VecG (C.each n) m Y (fun p i => a p i.1) :=
  VecG.pull ha (D:=C.each n) (fun _ x => x.1) (Gen.here (C.each n)).fst

theorem VecG.sub (ha : VecG C m Y a) (P : ∀ p, C.D p → Prop) :
    VecG (C.sub P) m Y (fun p i => a p i.val) :=
  VecG.pull ha (D:=C.sub P) (fun _ x => x.val) (Gen.here (C.sub P))

def pad (a : C.Vec m Y) (b : C.Data Y) : C.Data (.tab Y) :=
  fun p x i => if e : i.val < m p.t then a p x ⟨i.val,e⟩ else b p x

theorem VecG.pack (ha : VecG C m Y a) (h : Expo m) {b : C.Data Y} (hb : Gen C Y b) :
    Gen C (.tab Y) (pad a b) := by
  apply Gen.table
  let r : C.Aux := fun p _ => p.N
  let P := fun (p : Stage) (i : (C.each r).D p) => i.2.val < m p.t
  refine Gen.split (NatG.lt (NatG.index r) (NatG.slot h)) ?_ ?_
  · let D := (C.each r).sub P
    let j : ∀ p, D.D p → Fin (m p.t) := fun _ i => ⟨i.val.2.val,i.property⟩
    have hx := VecG.cell (i:=j) (VecG.sub (VecG.each ha r) P)
      (Gen.here D).snd
    exact hx.change fun _ x => by simp [pad,j,show x.val.2.val < _ from x.property]
  · exact (Gen.sub (hb.each r) (fun p x => ¬ P p x)).change fun _ x => by
      simp [pad,show ¬x.val.2.val < _ from x.property]

theorem Gen.unpack {b : C.Data Y} (ha : Gen C (.tab Y) (pad a b)) (h : Expo m) :
    VecG C m Y a := by
  let r : C.Aux := fun p _ => m p.t
  refine ((ha.each r).cell (NatG.index r)).congr ?_
  filter_upwards [space h] with p e
  intro i
  have hi : i.2.val < m p.t := i.2.isLt
  simp [addr,pad,hi.trans e,hi]

abbrev Scope.VTrace (C : Scope) (m : ℕ → ℕ) (Y : Ty) :=
  ∀ p, C.D p → ℕ → Fin (m p.t) → Y.atStage p
def Scope.padded (f : C.VTrace m Y) (b : C.Data Y) : C.Trace (.tab Y) :=
  fun p x k => pad (C:=C) (m:=m) (Y:=Y) (fun p x => f p x k) b p x

theorem VecG.loop (f : C.VTrace m .nat) (hm : Expo m)
    (hf : ∀ᶠ p in stages, ∀ x j k, f p x j k ≤ p.N)
    {b : C.Data .nat} (hb : Gen C .nat b) (hs : Fits C b) (hn : NatG C n) (hfit : Fits C n)
    (hz : VecG C m .nat (fun p x => f p x 0))
    (hstep : let D := C.walk n (.tab .nat) (Scope.padded f b)
             VecG D m .nat (fun p i => f p i.1 i.2.val) →
             VecG D m .nat (fun p i => f p i.1 (i.2.val+1))) :
    VecG C m .nat (fun p x => f p x (n p x)) := by
  let g := Scope.padded f b
  let D := C.walk n (.tab .nat) g
  have ha : VecG D m .nat (fun p i => f p i.1 i.2.val) :=
    Gen.unpack (b:=fun p i => b p i.1) (Gen.state n g) hm
  have he : Advances n g := by
    obtain ⟨a,ca,ua⟩ := VecG.pack (hstep ha) hm (hb.walk n g)
    refine ⟨.seq a NumberHeight.clamp,ca.seq NumberHeight.clamp_control,
      NumberHeight.clamp_linear a,?_⟩
    filter_upwards [ua,hf,hs] with p u v w
    intro x
    change NumberHeight.clamp.eval p.pos p.seed (Expr.assign p.N p.t)
      (a.on p (D.val p x)) = _
    rw [NumberHeight.clamp_eval,u]
    funext z
    apply min_eq_left
    dsimp [pad]
    split
    · exact v _ _ _
    · exact w _
  have hr := Gen.linear g hn hfit (VecG.pack hz hm hb) he
  exact Gen.unpack (b:=b) hr hm

end WLMI.Design
end

/-! # A finite family of sets with an executable membership test -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

open Spectrum
variable {m n c : ℕ → ℕ}
  {a : C.Vec m .nat} {i j k : C.Aux}

structure Survey (m n : ℕ → ℕ) where
  width : Expo m
  size : Expo n
  set : ∀ t, Fin (n t) → Finset (Fin (m t))
  member : ∀ {C : Scope} (z : ∀ p, C.D p → Fin (n p.t)) (x : ∀ p, C.D p → Fin (m p.t)),
    NatG C (fun p w => (z p w).val) → NatG C (fun p w => (x p w).val) →
    Test C (fun p w => x p w ∈ set p.t (z p w))

theorem VecG.place (ha : VecG C m .nat a) (hi : NatG C i) (hj : NatG C j) :
    VecG C m .nat (fun p w => Spectrum.place (a p w) (i p w) (j p w)) :=
  Gen.ite (NatG.eq (NatG.index _) (Gen.each hi _)) (Gen.each hj _) ha

theorem Small.factor (hc : Expo c) (hi : NatG C i) (hk : NatG C k)
    (ha : VecG C m .nat a) {x : ∀ p, C.D p → Fin (m p.t)}
    (hx : NatG C (fun p w => (x p w).val)) :
    Small C (fun p w => Spectrum.factor (c p.t) (i p w) (k p w) (a p w) (x p w)) :=
  Small.ite (hx.lt hi) (Small.ite (NatG.eq (VecG.cell (i:=x) ha hx) hk) Small.zero Small.one)
    (Small.miss hc)

variable (s : Survey m n)

theorem RlG.chance (hc : Expo c) (hi : NatG C i) (hk : NatG C k)
    (ha : VecG C m .nat a) {z : ∀ p, C.D p → Fin (n p.t)}
    (hz : NatG C (fun p w => (z p w).val)) :
    RlG C (fun p w => Spectrum.chance (c p.t) (i p w) (k p w) (a p w) (s.set p.t (z p w))) := by
  let r : C.Aux := fun p _ => m p.t
  let f := fun p w (x : Fin (m p.t)) => if x ∈ s.set p.t (z p w) then
    Spectrum.factor (c p.t) (i p w) (k p w) (a p w) x else 1
  have t := s.member (C:=C.each r) (fun p v => z p v.1) (fun _ v => v.2)
    (Gen.each hz r) (NatG.index r)
  have g := Small.factor (C:=C.each r) hc (Gen.each hi r) (Gen.each hk r) (VecG.each ha r)
    (x:=fun _ v => v.2) (NatG.index r)
  refine (RlG.prodFin (f:=f) (NatG.slot s.width) (Fits.cap s.width)
    (Small.ite t g Small.one)).change fun p w => ?_
  simp only [f,←prod_filter,filter_mem_eq_inter,univ_inter,Spectrum.chance]

theorem RlG.risk (hc : Expo c) (hi : NatG C i) (ha : VecG C m .nat a) :
    RlG C (fun p w => Spectrum.risk (s.set p.t) (c p.t) (i p w) (a p w)) := by
  unfold Spectrum.risk
  let r : C.Aux := fun p _ => n p.t
  let d : (C.each r).Aux := fun p _ => c p.t
  refine RlG.sumFin (NatG.slot s.size) (Fits.cap s.size)
    (RlG.sum (NatG.slot hc) (Fits.cap hc) ?_)
  exact RlG.chance s hc (Gen.each (Gen.each hi r) d) (NatG.index d)
    (VecG.each (VecG.each ha r) d) (z:=fun _ v => v.1.2) (Gen.each (NatG.index r) d)

end WLMI.Design
end

/-! # A fixed expression for the conditional-expectation coloring -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

open Spectrum
variable {m n c : ℕ → ℕ}
  {a : C.Vec m .nat} {i j k : C.Aux}

variable (s : Survey m n)

theorem Survey.step (hc : Expo c) (hi : NatG C i) (ha : VecG C m .nat a) :
    VecG C m .nat (fun p w =>
      Spectrum.next (s.set p.t) (c p.t) (i p w) (a p w)) := by
  unfold Spectrum.next
  refine VecG.place ha hi (NatG.best (NatG.slot hc) (Fits.cap hc) ?_)
  let r : C.Aux := fun p _ => c p.t
  exact RlG.risk s hc (NatG.add (Gen.each hi r) (NatG.const 1))
    (VecG.place (VecG.each ha r) (Gen.each hi r) (NatG.index r))

def Survey.labels (c : ℕ → ℕ) (t : ℕ) : Board (m t) :=
  Spectrum.sweep (s.set t) (c t) (m t)

theorem Survey.compile (hc : Expo c) :
    VecG C m .nat (fun p _ => s.labels c p.t) := by
  let r : C.Aux := fun p _ => m p.t
  let f : C.VTrace m .nat := fun p _ j => Spectrum.sweep (s.set p.t) (c p.t) j
  have bound : ∀ᶠ p in stages, ∀ x j k, f p x j k ≤ p.N := by
    filter_upwards [space hc] with p u
    intro x j k
    dsimp only [f]
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [Spectrum.sweep,Spectrum.next,Spectrum.place]
      split
      · by_cases z : 0 < c p.t
        · exact (Spectrum.best_spec z _).1.le.trans u.le
        · rw [Nat.eq_zero_of_not_pos z]
          simp [Spectrum.best,Spectrum.first]
      · exact ih
  refine VecG.loop f s.width bound (NatG.const 0)
    (Eventually.of_forall fun _ _ => Nat.zero_le _) (NatG.slot s.width) (Fits.cap s.width)
    (NatG.const 0) ?_
  intro D ha
  have hi : NatG D (fun _ x => x.2.val) := (Gen.here D).snd.fst
  exact s.step hc hi ha

theorem Survey.label (hc : Expo c) (x : ∀ p, C.D p → Fin (m p.t))
    (hx : NatG C (fun p w => (x p w).val)) :
    NatG C (fun p w => s.labels c p.t (x p w)) :=
  VecG.cell (i:=x) (s.compile hc) hx

def pickFin {l : ℕ} (P : Fin l → Prop) :=
  Spectrum.first l (fun j => ∃ h : j < l, P ⟨j,h⟩)

theorem pickFin_spec {l : ℕ} {P : Fin l → Prop} (h : ∃ i, P i) :
    ∃ i, (i:Fin l).val = pickFin P ∧ P i := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨_,he,hp⟩ := first_spec (P:=fun j => ∃ h : j < l, P ⟨j,h⟩)
    ⟨x.val,x.isLt,x.isLt,hx⟩
  exact ⟨⟨_,he⟩,rfl,hp⟩

theorem NatG.pickFin {r : C.Aux} {P : ∀ p x, Fin (r p x) → Prop}
    (hr : NatG C r) (s : Fits C r) (hp : Test (C.each r) (fun p x => P p x.1 x.2)) :
    NatG C (fun p x => Design.pickFin (P p x)) := by
  unfold Design.pickFin
  refine NatG.first hr s (hp.change ?_)
  intro p x
  exact ⟨fun h => ⟨x.2.isLt,h⟩,fun ⟨_,h⟩ => h⟩

def Survey.witness (c : ℕ → ℕ) (t : ℕ) (z : Fin (n t)) (u : ℕ) :=
  pickFin fun x => x ∈ s.set t z ∧ s.labels c t x = u

theorem Survey.locate (hc : Expo c) (z : ∀ p, C.D p → Fin (n p.t))
    (hz : NatG C (fun p w => (z p w).val)) (hk : NatG C k) :
    NatG C (fun p w => s.witness c p.t (z p w) (k p w)) := by
  let r : C.Aux := fun p _ => m p.t
  unfold witness
  refine NatG.pickFin (NatG.slot s.width) (Fits.cap s.width) ?_
  exact (s.member (C:=C.each r) (fun p x => z p x.1) (fun _ x => x.2) (Gen.each hz r)
    (NatG.index r)).and (NatG.eq (s.compile hc) (Gen.each hk r))

theorem Survey.guarantee {t l : ℕ} (hc : 1 ≤ c t) (hs : ∀ z, c t*l ≤ #(s.set t z))
    (ht : n t * c t < 2^l) (z : Fin (n t)) (u : Fin (c t)) :
    ∃ x, x.val = s.witness c t z u.val ∧ x ∈ s.set t z ∧ s.labels c t x = u.val :=
  pickFin_spec (hits (s.set t) hc hs (by simpa using ht) z u)

end WLMI.Design
end

/-!
# Finite coordinate types with explicit numbering

All valid coordinates have an index bounded by an exponential in
the small height, so a single index uses only O(height) bits.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}

structure Band where
  Obj : ℕ → Type
  n : ℕ → ℕ
  num : ∀ t, Obj t ≃ Fin (n t)
  size : Expo n
  [face : ∀ t, Fintype (Obj t)]
  [pos : ∀ t, Nonempty (Obj t)]

attribute [instance] Band.face Band.pos

theorem Band.card (B : Band) (t : ℕ) : count (B.Obj t) = B.n t :=
  (Fintype.card_congr (B.num t)).trans (Fintype.card_fin _)

theorem Band.nonzero (B : Band) (t : ℕ) : 1 ≤ B.n t := by
  rw [← B.card]; exact Fintype.card_pos

abbrev Scope.Item (C : Scope) (B : Band) := ∀ p, C.D p → B.Obj p.t

def Rep (C : Scope) (B : Band) (x : C.Item B) :=
  NatG C (fun p i => (B.num p.t (x p i)).val)

variable {U V W : Band} {x y : C.Item U}
theorem Rep.nat (h : Rep C U x) :
    NatG C (fun p i => (U.num p.t (x p i)).val) := h

theorem Rep.change (h : Rep C U x) (e : ∀ p i, x p i = y p i) : Rep C U y :=
  h.nat.change fun _ _ => by rw [e]

theorem Rep.eq (hx : Rep C U x) (hy : Rep C U y) :
    Test C (fun p i => x p i = y p i) :=
  (hx.nat.eq hy.nat).change fun p i => by simp [←Fin.ext_iff]

theorem Rep.each (h : Rep C U x) (k : C.Aux) :
    Rep (C.each k) U (fun p i => x p i.1) := Gen.each h.nat k

theorem Rep.decode (U : Band) (i : ∀ p, C.D p → Fin (U.n p.t))
    (h : NatG C (fun p w => (i p w).val)) :
    Rep C U (fun p w => (U.num p.t).symm (i p w)) :=
  h.change fun _ _ => by simp

abbrev Band.std (A : Type) [Fintype A] [Nonempty A] : Band :=
  ⟨fun _ => A,fun _ => count A,fun _ => Fintype.equivFin A,Expo.const _⟩

abbrev Band.single : Band := .std Unit

abbrev Band.fin (ha : Expo a) (hp : ∀ t, 1 ≤ a t) : Band := by
  letI : ∀ t, Nonempty (Fin (a t)) := fun t => ⟨⟨0,hp t⟩⟩
  exact ⟨fun t => Fin (a t),a,fun _ => Equiv.refl _,ha⟩

abbrev Band.pair (U V : Band) : Band :=
  ⟨fun t => U.Obj t × V.Obj t,fun t => U.n t*V.n t,
    fun t => ((U.num t).prodCongr (V.num t)).trans finProdFinEquiv,
    U.size.mul V.size⟩

infixr:60 " ⊠ᵦ " => Band.pair

theorem Rep.unit {x : C.Item Band.single} : Rep C .single x := by
  refine (NatG.const 0).change fun p i => ?_
  have h := (Band.single.num p.t (x p i)).isLt
  have e : Band.single.n p.t = 1 := Fintype.card_unit
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h.trans_eq e))).symm

theorem Rep.pair {y : C.Item V} (h : Rep C U x) (g : Rep C V y) :
    Rep C (U ⊠ᵦ V) (fun p i => (x p i,y p i)) :=
  g.nat.add ((NatG.slot V.size).mul h.nat)

theorem Rep.fst {z : C.Item (U ⊠ᵦ V)} (h : Rep C (U ⊠ᵦ V) z) :
    Rep C U (fun p i => (z p i).1) := by
  refine (h.nat.div (NatG.slot V.size)).change fun p i => ?_
  have e := congrArg (fun a : Fin (U.n p.t) × Fin (V.n p.t) => a.1.val)
    (finProdFinEquiv.symm_apply_apply
      (U.num p.t (z p i).1,V.num p.t (z p i).2))
  exact e

theorem Rep.snd {z : C.Item (U ⊠ᵦ V)} (h : Rep C (U ⊠ᵦ V) z) :
    Rep C V (fun p i => (z p i).2) := by
  refine (h.nat.mod (NatG.slot V.size)).change fun p i => ?_
  exact congrArg (fun a : Fin (U.n p.t) × Fin (V.n p.t) => a.2.val)
    (finProdFinEquiv.symm_apply_apply
      (U.num p.t (z p i).1,V.num p.t (z p i).2))

end WLMI.Design
end

/-! # Exponentiation of indices is charged and clipped at the table size -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

variable {x y : C.Aux}
theorem NatG.min (h : NatG C x) (g : NatG C y) :
    NatG C (fun p i => Min.min (x p i) (y p i)) :=
  (Gen.ite (h.le g) h g).change fun _ _ => by exact (min_def _ _).symm

theorem NatG.pow (h : NatG C x) (g : NatG C y) (s : Fits C y)
    (_a : Fits C (fun p i => x p i ^ y p i)) :
    NatG C (fun p i => x p i ^ y p i) := by
  let f : C.Trace .nat := fun p i j => x p i ^ j
  refine Gen.linear f g s ((NatG.const 1).change fun _ _ => by simp [f]) ?_
  refine Advances.gather f .mul (Gen.each h y) ?_
  intro p i
  simp [Op.eval,f,pow_succ]

theorem KG.pow {x : C.Data .field} (h : KG C x) (g : NatG C y) (s : Fits C y) :
    KG C (fun p i => (x p i:p.K) ^ y p i) := by
  let f : C.Trace .field := fun p i j => (x p i:p.K) ^ j
  refine Gen.linear f g s (KG.one.change fun _ _ => by simp [f]) ?_
  refine Advances.gather f .kmul (Gen.each h y) ?_
  intro p i
  simp [Op.eval,f,pow_succ]

end WLMI.Design
end

/-! # Numbering words, including variable radix alphabets -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

abbrev Band.word (U : Band) (d : ℕ → ℕ) (h : Expo (fun t => U.n t ^ d t)) : Band :=
  ⟨fun t => Fin (d t) → U.Obj t,fun t => U.n t ^ d t,
    fun t => (Equiv.arrowCongr (Equiv.refl _) (U.num t)).trans finFunctionFinEquiv,h⟩

variable {h : Expo (fun t => U.n t ^ d t)}
  {z : C.Item (U.word d h)} {i : ∀ p, C.D p → Fin (d p.t)}

theorem Band.radix (hd : Expo d) (h : Expo (fun t => U.n t ^ d t))
    (hi : NatG C (fun p w => (i p w).val)) :
    NatG C (fun p w => U.n p.t ^ (i p w).val) := by
  exact (NatG.slot U.size).pow hi
    (Fits.bound hd (Eventually.of_forall fun _ _ => (i _ _).isLt.le))
    (Fits.bound h (Eventually.of_forall fun p w =>
      Nat.pow_le_pow_right (U.nonzero p.t) (i p w).isLt.le))

theorem Rep.digit (hx : Rep C (U.word d h) z) (hd : Expo d)
    (hi : NatG C (fun p w => (i p w).val)) :
    Rep C U (fun p w => z p w (i p w)) := by
  refine ((hx.nat.div (Band.radix (i:=i) hd h hi)).mod (NatG.slot U.size)).change fun p w => ?_
  exact congrArg (fun a : Fin (d p.t) → Fin (U.n p.t) => (a (i p w)).val)
    (finFunctionFinEquiv.symm_apply_apply (fun j => U.num p.t (z p w j)))

theorem Rep.word (hd : Expo d)
    (hx : Rep (C.each (fun p _ => d p.t)) U (fun p i => z p i.1 i.2)) :
    Rep C (U.word d h) z := by
  let r : C.Aux := fun p _ => d p.t
  have b := Band.radix (C:=C.each r) (i:=fun _ v => v.2) hd h (NatG.index r)
  exact NatG.sumFin (f:=fun p w j => (U.num p.t (z p w j)).val * U.n p.t ^ j.val)
    (NatG.slot hd) (Fits.cap hd) (hx.nat.mul b)

abbrev Band.power (U : Type) [Fintype U] [Nonempty U] :
    Band := (Band.std U).word id (Expo.grow (count U))

end WLMI.Design
end
