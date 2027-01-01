import WLMI.Circuits.DeckCopies

/-! # Every length, layer dimension and coordinate is generated uniformly -/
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

structure Drawn (s : ∀ p : Stage, Deck p.K) : Prop where
  len : ∀ {C : Scope}, NatG C (fun p _ => (s p).len)
  rows : ∀ {C : Scope} {i : C.Aux}, NatG C i →
    NatG C (fun p w => ((s p).layer (i p w)).rows)
  cols : ∀ {C : Scope} {i : C.Aux}, NatG C i →
    NatG C (fun p w => ((s p).layer (i p w)).cols)
  data : ∀ {C : Scope} {i x y : C.Aux}, NatG C i → NatG C x → NatG C y →
    KG C (fun p w => ((s p).layer (i p w)).data (x p w) (y p w))

theorem Drawn.join (h : Drawn s) (g : Drawn q) :
    Drawn (fun p => (s p).join (q p)) := by
  constructor
  · exact NatG.add h.len g.len
  · intro C i hi
    refine (Gen.ite (hi.lt h.len) (h.rows hi) (g.rows (hi.sub h.len))).change ?_
    intro p w; dsimp only [Deck.join]; split <;> rfl
  · intro C i hi
    refine (Gen.ite (hi.lt h.len) (h.cols hi) (g.cols (hi.sub h.len))).change ?_
    intro p w; dsimp only [Deck.join]; split <;> rfl
  · intro C i x y hi hx hy
    refine (Gen.ite (hi.lt h.len) (h.data hi hx hy)
      (g.data (hi.sub h.len) hx hy)).change ?_
    intro p w; dsimp only [Deck.join]; split <;> rfl

theorem Drawn.rightCopy (h : Drawn s) (hd : Expo d) :
    Drawn (fun p => (s p).map (Panel.rightCopy (d p.t))) := by
  constructor
  · exact h.len
  · exact fun hi => NatG.mul (h.rows hi) (NatG.slot hd)
  · exact fun hi => NatG.mul (h.cols hi) (NatG.slot hd)
  · intro C i x y hi hx hy
    have a := NatG.slot (C:=C) hd
    exact Gen.ite ((hx.mod a).eq (hy.mod a)) (h.data hi (hx.div a) (hy.div a)) KG.zero

theorem Drawn.leftCopy (h : Drawn s) (hd : Expo d) :
    Drawn (fun p => (s p).map (Panel.leftCopy (d p.t))) := by
  constructor
  · exact h.len
  · exact fun hi => NatG.mul (NatG.slot hd) (h.rows hi)
  · exact fun hi => NatG.mul (NatG.slot hd) (h.cols hi)
  · intro C i x y hi hx hy
    exact Gen.ite ((hx.div (h.rows hi)).eq (hy.div (h.cols hi)))
      (h.data hi (hx.mod (h.rows hi)) (hy.mod (h.cols hi))) KG.zero

def Band.modulo (U : Band) (t i : ℕ) : U.Obj t :=
  (U.num t).symm ⟨i%U.n t,Nat.mod_lt _ (U.nonzero t)⟩

@[simp] theorem Band.mod_num (U : Band) (t : ℕ) (x : U.Obj t) :
    U.modulo t (U.num t x).val = x := by
  apply (U.num t).injective
  simp only [modulo,Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (U.num t x).isLt)

theorem Band.load (U : Band) {i : C.Aux} (h : NatG C i) :
    Rep C U (fun p w => U.modulo p.t (i p w)) :=
  (h.mod (NatG.slot U.size)).change fun _ _ => by simp [modulo]

def panel {U V : Band} (A : Mat U V) (p : Stage) : Panel p.K :=
  ⟨U.n p.t,V.n p.t,fun i j => A p (U.modulo p.t i) (V.modulo p.t j)⟩

theorem panel_ok (A : Mat U V) (p : Stage) :
    ∀ x y, (panel A p).data (U.num p.t x).val (V.num p.t y).val = A p x y := by
  simp [panel]

theorem Drawn.flat (h : Entries A) : Drawn (fun p => .single (panel A p)) :=
  ⟨NatG.const 1,fun _ => NatG.slot U.size,fun _ => NatG.slot V.size,
    fun _ hx hy => h (U.load hx) (V.load hy)⟩

end WLMI.Design
end

/-! # A uniformly generated first encoder with near-linear total layer size -/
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

def Efficient {U V : Band} (A : Mat U V) :=
  ∃ s e, Drawn s ∧ Poly e ∧ ∀ᶠ p in stages,
    Records (U.num p.t) (V.num p.t) (A p) (s p) ∧ (s p).cost ≤ e p.t * U.n p.t ∧
      (s p).len ≤ e p.t

theorem Efficient.flat (ha : Entries A) (he : Poly a)
    (h : ∀ᶠ p in stages, 1+U.n p.t+V.n p.t+nz (A p) ≤ a p.t*U.n p.t) :
    Efficient A := by
  refine ⟨_,_,Drawn.flat ha,he,?_⟩
  filter_upwards [h] with p h
  refine ⟨.single rfl rfl (panel_ok A p),?_,?_⟩
  · rw [Deck.cost_one,Panel.cost_eq rfl rfl (panel_ok A p)]
    exact h
  · change 1 ≤ a p.t
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero (by omega : a p.t ≤ 0),zero_mul] at h
    omega

theorem Efficient.column (ha : Entries A) (h : ∀ᶠ p in stages, V.n p.t ≤ U.n p.t)
    (hf : ∀ᶠ p in stages, ∃ g : V.Obj p.t → U.Obj p.t, ∀ x y, x ≠ g y → A p x y = 0) :
    Efficient A := by
  apply Efficient.flat ha (Poly.const 4)
  filter_upwards [h,hf] with p h hf
  obtain ⟨g,hg⟩ := hf
  have e := (nz_col g hg).trans_eq (V.card p.t)
  have hp := U.nonzero p.t
  omega

theorem Efficient.project {f : Route V U} (h : Regular V U f)
    (he : ∀ᶠ p in stages, V.n p.t ≤ U.n p.t) :
    Efficient (U:=U) (V:=V) (fun p => Weave.project (f p.t)) :=
  Efficient.column (Entries.project h) he
    (Eventually.of_forall fun p => ⟨f p.t,fun _ _ h => delta_ne h⟩)

theorem Efficient.mul (ha : Efficient A) (hb : Efficient B)
    (h : ∀ᶠ p in stages, V.n p.t ≤ U.n p.t) :
    Efficient (U:=U) (V:=W) (fun p => A p*B p) := by
  obtain ⟨s,a,hs,pa,sa⟩ := ha
  obtain ⟨q,b,hq,pb,qb⟩ := hb
  refine ⟨_,_,hs.join hq,pa.add pb,?_⟩
  filter_upwards [sa,qb,h] with p sa qb h
  refine ⟨sa.1.join qb.1,?_,Nat.add_le_add sa.2.2 qb.2.2⟩
  rw [Deck.cost_join,add_mul]
  exact Nat.add_le_add sa.2.1 (qb.2.1.trans (Nat.mul_le_mul_left _ h))

theorem Efficient.kr (ha : Efficient A) (he : Efficient E)
    (h : ∀ᶠ p in stages, T.n p.t ≤ W.n p.t) :
    Efficient (U:=U ⊠ᵦ W) (V:=V ⊠ᵦ T) (fun p => A p ⊗ₖ E p) := by
  obtain ⟨s,a,hs,pa,sa⟩ := ha
  obtain ⟨q,b,hq,pb,qb⟩ := he
  refine ⟨_,_,(hq.leftCopy U.size).join (hs.rightCopy T.size),pb.add pa,?_⟩
  filter_upwards [sa,qb,h] with p sa qb h
  have left := qb.1.leftCopy (U.num p.t) (U.nonzero p.t)
  have right := sa.1.rightCopy (T.num p.t) (T.nonzero p.t)
  refine ⟨?_,?_,Nat.add_le_add qb.2.2 sa.2.2⟩
  · simpa only [←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] using left.1.join right.1
  · rw [Deck.cost_join]
    apply le_trans (Nat.add_le_add left.2 right.2)
    apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ qb.2.1) (Nat.mul_le_mul sa.2.1 h))
    change _ ≤ (b p.t+a p.t)*(U.n p.t*W.n p.t)
    exact le_of_eq (by ring)

end WLMI.Design
end

/-! # Closure of generated substitutions under composition and products -/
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

namespace Frame

def Step (P Q : Frame) :=
  (∀ᶠ p in stages, Q.X.n p.t ≤ P.X.n p.t) ∧
  ∃ (A : Mat P.X Q.X) (B : Mat P.Y Q.Y) (Z : Mat P.Z Q.Z),
    Efficient A ∧ Entries B ∧ Entries Z ∧
    ∀ᶠ p in stages, (P.form p).Maps (Q.form p) (A p) (B p) (Z p)

theorem Step.pull {x : Route Q.X P.X} {y : Route Q.Y P.Y} {z : Route Q.Z P.Z}
    (hx : Regular Q.X P.X x) (hy : Regular Q.Y P.Y y) (hz : Regular Q.Z P.Z z)
    (hl : ∀ᶠ p in stages, Q.X.n p.t ≤ P.X.n p.t)
    (h : ∀ᶠ p in stages, ∀ i j k, Q.val p i j k =
      P.val p (x p.t i) (y p.t j) (z p.t k)) : P.Step Q := by
  refine ⟨hl,_,_,_,Efficient.project hx hl,Entries.project hy,Entries.project hz,?_⟩
  filter_upwards [h] with p h
  intro i j k
  apply (h i j k).trans
  simp only [Tri.eval,project,of_apply]
  simp_rw [sum_delta]

theorem Iso.step (h : P.Iso Q) : P.Step Q := by
  obtain ⟨a,b,c,h⟩ := h.symm
  exact Step.pull a.run b.run c.run (eventually_height (a.size.mono fun _ h => h.le)) h

theorem Step.refl (P : Frame) : P.Step P :=
  (Iso.refl P).step

theorem Step.chain (h : P.Step Q) (g : Q.Step S) : P.Step S := by
  obtain ⟨l,_,_,_,a,b,c,h⟩ := h
  obtain ⟨t,_,_,_,x,y,z,g⟩ := g
  exact ⟨(t.and l).mono fun _ p => p.1.trans p.2,_,_,_,a.mul x l,b.mul y,c.mul z,
    (h.and g).mono fun _ p => p.1.chain p.2⟩

theorem Step.flip (h : P.Step Q) : P.flip.Step Q.flip := by
  obtain ⟨l,_,_,_,a,b,c,h⟩ := h
  exact ⟨l,_,_,_,a,c,b,h.mono fun _ h => h.flip⟩

theorem Step.box (h : P.Step Q) (g : R.Step S) : (P.box R).Step (Q.box S) := by
  obtain ⟨l,_,_,_,a,b,c,h⟩ := h
  obtain ⟨t,_,_,_,x,y,z,g⟩ := g
  exact ⟨(l.and t).mono fun _ p => Nat.mul_le_mul p.1 p.2,
    _,_,_,a.kr x t,b.kr y,c.kr z,(h.and g).mono fun _ p => p.1.box p.2⟩

theorem Step.adjust (h : P.Step Q) (a : P.Iso R) (b : Q.Iso S) : R.Step S :=
  (a.symm.step.chain h).chain b.step

end Frame

def Moves (F G : Family) : Prop := Quotient.liftOn₂ F G Frame.Step
  fun _ _ _ _ a b => propext ⟨fun h => h.adjust a b,
    fun h => h.adjust (Frame.Iso.symm a) (Frame.Iso.symm b)⟩

theorem Frame.Step.apply (h : P.Step Q) : Moves (family P) (family Q) := h
theorem Moves.step (h : Moves (family P) (family Q)) : P.Step Q := h

theorem Moves.id (F : Family) : Moves F F :=
  Quotient.inductionOn F Frame.Step.refl

theorem Moves.chain (h : Moves F G) (g : Moves G H) : Moves F H := by
  revert h g
  exact Quotient.inductionOn₃ F G H fun _ _ _ h g => Frame.Step.chain h g

theorem Moves.swap (h : Moves F G) : Moves F.flip G.flip := by
  revert h
  exact Quotient.inductionOn₂ F G fun _ _ h => Frame.Step.flip h

theorem Moves.mul (h : Moves F G) (g : Moves H L) : Moves (F*H) (G*L) := by
  revert h g
  refine Quotient.inductionOn₂ F G fun _ _ => ?_
  exact Quotient.inductionOn₂ H L fun _ _ h g => Frame.Step.box h g

theorem Moves.adjust (h : Moves F G) (hp : H = F) (hq : L = G) : Moves H L :=
  hp.symm ▸ hq.symm ▸ h

end WLMI.Design
end
