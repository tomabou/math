import WLMI.Circuits.BandWord

/-! # Fixed local tables and enumeration in an explicit coordinate system -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  {x : C.Item (.std A)} {X : Ty}

theorem Rep.const (u : A) : Rep C (.std A) (fun _ _ => u) :=
  NatG.const ((Fintype.equivFin A) u).val

theorem Rep.select (hx : Rep C (.std A) x)
    (f : A → C.Data X) (h : ∀ u, Gen C X (f u)) :
    Gen C X (fun p w => f (x p w) p w) := by
  let a : A := Classical.ofNonempty
  have b (s : Finset A) : Gen C X
      (fun p w => f (if x p w ∈ s then x p w else a) p w) := by
    induction s using Finset.induction_on with
    | empty => simpa using h a
    | @insert u s _ ih =>
      refine (Gen.ite (hx.eq (Rep.const u)) (h u) ih).change fun p i => ?_
      by_cases e : x p i = u <;> simp [e]
  simpa using b univ

theorem Rep.map (hx : Rep C (.std A) x) (f : A → B) :
    Rep C (.std B) (fun p w => f (x p w)) :=
  hx.select (X:=.nat) (fun a _ _ => ((Fintype.equivFin B) (f a)).val)
    (fun _ => NatG.const _)

theorem Rep.test (hx : Rep C (.std A) x) (P : A → Prop) :
    Test C (fun p w => P (x p w)) := by
  exact hx.select (X:=.bit)
    (fun a _ _ => @decide (P a) (Classical.propDecidable _))
    (fun a => by by_cases e : P a <;> simp [e,show Gen C .bit (fun _ _ => true) from BitG.yes,
      show Gen C .bit (fun _ _ => false) from BitG.no])

theorem Rep.link {y : C.Item (.std B)} (hx : Rep C (.std A) x)
    (hy : Rep C (.std B) y) : Rep C (.std (A × B)) (fun p w => (x p w,y p w)) :=
  hx.select (X:=.nat) (fun a p w => ((Fintype.equivFin (A×B)) (a,y p w)).val)
    (fun a => (hy.map (fun b => (a,b))).nat)

abbrev Band.scan (U : Band) (C : Scope) := C.each (fun p _ => U.n p.t)
abbrev Band.item (U : Band) (C : Scope) : (U.scan C).Item U :=
  fun p i => (U.num p.t).symm i.2

theorem Band.read (U : Band) (C : Scope) : Rep (U.scan C) U (U.item C) :=
  Rep.decode (C:=U.scan C) U (fun _ i => i.2) (NatG.index _)

theorem KG.over (U : Band) {f : ∀ p, C.D p → U.Obj p.t → p.K}
    (h : KG (U.scan C) (fun p i => f p i.1 (U.item C p i))) :
    KG C (fun p x => ∑ u, f p x u) := by
  refine (KG.sumFin (f:=fun p x i => f p x ((U.num p.t).symm i)) (NatG.slot U.size)
    (Fits.cap U.size) h).change fun p x => ?_
  exact Equiv.sum_comp (U.num p.t).symm _

theorem NatG.over (U : Band) {f : ∀ p, C.D p → U.Obj p.t → ℕ}
    (h : NatG (U.scan C) (fun p i => f p i.1 (U.item C p i))) :
    NatG C (fun p x => ∑ u, f p x u) := by
  refine (NatG.sumFin (f:=fun p x i => f p x ((U.num p.t).symm i)) (NatG.slot U.size)
    (Fits.cap U.size) h).change fun p x => ?_
  exact Equiv.sum_comp (U.num p.t).symm _

end WLMI.Design
end

/-! # Ordering a subset by the index in the full enumeration -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

variable {m' : ℕ} {A : Type} [Fintype A] {tag : A → ℕ}

def preceding (tag : A → ℕ) (x : A) := univ.filter (fun y => tag y < tag x)

theorem preceding_lt (tag : A → ℕ) (x : A) :
    #(preceding tag x) < count A := by
  rw [count,←card_univ]
  apply card_lt_card
  apply (ssubset_iff_of_subset (subset_univ _)).mpr
  exact ⟨x,mem_univ _,by simp [preceding]⟩

theorem preceding_inc {x y : A} (h : tag x < tag y) :
    #(preceding tag x) < #(preceding tag y) := by
  have s : preceding tag x ⊆ preceding tag y :=
    fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.trans h⟩
  exact card_lt_card ((ssubset_iff_of_subset s).mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [preceding]⟩)

def rankIndex (h : Injective tag) : A ≃ Fin (count A) := by
  refine Equiv.ofBijective (fun x => ⟨_,preceding_lt tag x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [count]⟩)
  intro x y hx
  apply h
  have e : #(preceding tag x) = #(preceding tag y) := congrArg Fin.val hx
  exact le_antisymm (le_of_not_gt fun he => (preceding_inc he).ne e.symm)
    (le_of_not_gt fun he => (preceding_inc he).ne e)

theorem rank_eq (h : Injective tag) (x : A) :
    (rankIndex h x).val = ∑ u, if tag u < tag x then 1 else 0 := by
  simp only [sum_boole,Nat.cast_id]
  rfl

def prior (P : A → Prop) (tag : A → ℕ) (x : A) : ℕ :=
  ∑ y, if P y then (if tag y < tag x then 1 else 0) else 0

theorem subrank (h : Injective tag) (P : A → Prop) [Fintype (Subtype P)] (x : Subtype P) :
    (rankIndex (h.comp (Subtype.val_injective (p:=P))) x).val = prior P tag x.val := by
  rw [rank_eq]
  unfold prior
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro i hi
    have he : ¬P i := fun e => hi ⟨⟨i,e⟩,rfl⟩
    simp [he]
  · intro i
    simp [i.property]

theorem subrank_fin (h : Injective tag) (P : A → Prop) [Fintype (Subtype P)]
    (e : count (Subtype P) = m') (x : Subtype P) :
    prior P tag (x:A) < m' := by
  rw [←e,← subrank h P x]
  exact Fin.isLt _

theorem subrank_equiv (h : Injective tag) (P : A → Prop) [Fintype (Subtype P)]
    (e : count (Subtype P) = m') :
    Bijective (fun x : Subtype P => (⟨prior P tag x.val,subrank_fin h P e x⟩ : Fin m')) := by
  let f := (rankIndex (h.comp (Subtype.val_injective (p:=P)))).trans (finCongr e)
  have he : (fun x : Subtype P => (⟨prior P tag x.val,subrank_fin h P e x⟩ : Fin m')) = f :=
    funext fun x => Fin.ext (subrank h P x).symm
  exact he.symm ▸ f.bijective

end WLMI.Design
end

/-! # Selecting the element of a specified rank by a bounded search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical
variable {C D : Scope} {m n d a b : ℕ → ℕ}
variable {U V W T : Band}

theorem Rep.find {x : C.Item U} {P : ∀ p, C.D p → U.Obj p.t → Prop}
    (h : Test (U.scan C) (fun p j => P p j.1 (U.item C p j)))
    (e : ∀ᶠ p in stages, ∀ w z, P p w z ↔ z = x p w) :
    Rep C U x := by
  let R (p : Stage) (w : C.D p) (i : Fin (U.n p.t)) :=
    P p w ((U.num p.t).symm i)
  refine (NatG.pickFin (P:=R) (NatG.slot U.size) (Fits.cap U.size) h).congr ?_
  filter_upwards [e] with p e
  intro w
  have s : ∃ i, R p w i := ⟨U.num p.t (x p w),by simp [R,e]⟩
  obtain ⟨i,hi,hp⟩ := pickFin_spec s
  have hm := (e w _).mp hp
  rw [←hi,←hm]
  simp

abbrev Condition (U : Band) := ∀ t, U.Obj t → Prop

def Observable (U : Band) (P : Condition U) :=
  ∀ {C : Scope} {x : C.Item U}, Rep C U x → Test C (fun p w => P p.t (x p w))

variable {P : Condition U}
def Band.code (U : Band) (t : ℕ) : U.Obj t → ℕ := fun x => (U.num t x).val

theorem Band.clear (U : Band) (t : ℕ) : Injective (U.code t) :=
  Fin.val_injective.comp (U.num t).injective

theorem Observable.rank (hp : Observable U P) {x : C.Item U} (hx : Rep C U x) :
    NatG C (fun p w => prior (P p.t) (U.code p.t) (x p w)) := by
  unfold prior
  refine NatG.over U ?_
  have hu := U.read C
  exact Gen.classicalIf (hp hu) (Gen.ite (hu.nat.lt (hx.each _).nat)
    (NatG.const 1) (NatG.const 0)) (NatG.const 0)

variable [∀ t, Fintype (Subtype (P t))] [∀ t, Nonempty (Subtype (P t))]

abbrev Band.cut (U : Band) (P : Condition U) [∀ t, Fintype (Subtype (P t))]
    [∀ t, Nonempty (Subtype (P t))] : Band :=
  ⟨fun t => Subtype (P t),fun t => count (Subtype (P t)),
    fun t => rankIndex ((U.clear t).comp Subtype.val_injective),
    U.size.down (Eventually.of_forall fun t =>
      (Fintype.card_subtype_le (P t)).trans_eq (U.card t))⟩

theorem Rep.cut {x : C.Item (U.cut P)} (hp : Observable U P)
    (h : Rep C U (fun p w => (x p w).val)) :
    Rep C (U.cut P) x :=
  (hp.rank h).change fun p w => (subrank (U.clear _) _ (x p w)).symm

theorem Rep.out {x : C.Item (U.cut P)} (h : Rep C (U.cut P) x) (hp : Observable U P) :
    Rep C U (fun p w => (x p w).val) := by
  let M := U.cut P
  let R (p : Stage) (w : C.D p) (u : U.Obj p.t) :=
    P p.t u ∧ prior (P p.t) (U.code p.t) u = M.code p.t (x p w)
  have hu := U.read C
  refine Rep.find (P:=R) ((hp hu).and ((hp.rank hu).eq (h.each _).nat)) ?_
  refine Eventually.of_forall fun p w z => ?_
  constructor
  · rintro ⟨hz,e⟩
    have h₁ : M.code p.t ⟨z,hz⟩ = M.code p.t (x p w) :=
      (subrank (U.clear p.t) _ ⟨z,hz⟩).trans e
    exact congrArg Subtype.val (M.clear p.t h₁)
  · rintro rfl
    exact ⟨(x p w).property,(subrank (U.clear p.t) _ _).symm⟩

end WLMI.Design
end
