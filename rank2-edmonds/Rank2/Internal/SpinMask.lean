import Rank2.Internal.SpinHold

/-! Build a bitmap for the old preferred representatives from their
packed addresses. A root and two of its preferred neighbors are enough
to extract the enlarged cluster. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut Frag
open Bag (Graph)
variable {m n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {r : Directory m} {τ : Fin n → Fin m} {o : Fin m} {E : Fin m → Fin m → Prop}

def contains (u : Fin m) : Code (ListW m) Flag :=
  opposite (every fun i => opposite (both (.le (.number (i.val+1)) (.seq .arg .fst))
    (.seq (.pair (.atIdx (.seq .arg .snd) i) (.addr u)) (Bridge.Scene.same m))))

def bitmap (m : ℕ) : Code (ListW m) (Mask m) := .tab contains
def bitmapW (m : ℕ) := m*(m*23+3+2)

theorem contains_ok (g : Gauge K) (hr : Lists r τ) (u : Fin m) :
    Tests g (contains u) r (u ∈ Set.range τ) (m*23+3) 12 := by
  have hl := (Cost.arg (low_list g r)).left
  have hs := (Cost.arg (low_list g r)).right
  have ht := (Tests.every (fun i : Fin m =>
    (((Cost.number (A := ListW m) g r (i.val+1)).le hl).both
      (Tests.equal (hs.get i) (Cost.addr (A := ListW m) g r u))).opposite)).opposite
  rw [Fintype.card_fin,hr.count] at ht
  refine ht.iff ?_
  simp only [not_forall,not_not]
  constructor
  · rintro ⟨i,hi,he⟩
    refine ⟨⟨i.val,hi⟩,?_⟩
    rw [←hr.slots]
    exact he
  · rintro ⟨i,rfl⟩
    exact ⟨i.castLE hr.le,i.isLt,hr.slots i⟩

theorem bitmap_ok (g : Gauge K) (hr : Lists r τ) :
    Cost g (bitmap m) r (included (Set.range τ)) (bitmapW m) 12 :=
  tab_mask (contains_ok g hr)

abbrev Anchors (m : ℕ) := Both (Network m) (Mask m)

def anchors (E : Fin m → Fin m → Prop) (r : Directory m) (τ : Fin n → Fin m) :
    Anchors m K := ((Bag.matrix E,r.2),included (Set.range τ))

def pick (o : Fin m) : SiteAddr (Anchors m) m := .atIdx (.seq .fst .snd) o

def bothIn (o : Fin m) (p : Fin m × Fin m) : Code (Anchors m) Flag :=
  both (.atIdx .snd p.1) (both (.atIdx .snd p.2)
    (both (.flag (decide (p.1 ≠ p.2)))
      (both (.read (.atIdx (.seq .fst .fst) p.1) (pick o))
        (.read (.atIdx (.seq .fst .fst) p.2) (pick o)))))

def Two (E : Fin m → Fin m → Prop) (τ : Fin n → Fin m) (x : Fin m) (p : Fin m × Fin m) :=
  p.1 ∈ Set.range τ ∧ p.2 ∈ Set.range τ ∧ p.1 ≠ p.2 ∧ E p.1 x ∧ E p.2 x

theorem bothIn_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (r : Directory m)
    (τ : Fin n → Fin m) (o : Fin m) (p : Fin m × Fin m) :
    Tests g (bothIn o p) (anchors E r τ) (Two E τ (r.2 o) p) 23 0 := by
  have hl := Peek.fst (A := Network m) (B := Mask m) g (Bag.matrix E,r.2) (included (Set.range τ))
  have hm := Cost.snd (A := Network m) (Bag.matrix E,r.2) (low_mask g (Set.range τ))
  have ht := hl.left.cost (h := 0) (fun _ _ => trivial)
  have hu := (hl.right.cost (low_track g r.2)).get o
  have he := Tests.make (Cost.flag (A := Anchors m) g (anchors E r τ) (decide (p.1 ≠ p.2)))
    decide_eq_true_iff
  exact (at_mask hm p.1).both ((at_mask hm p.2).both (he.both
    ((read_mask (S := {x | E p.1 x}) (ht.get p.1) hu).both
      (read_mask (S := {x | E p.2 x}) (ht.get p.2) hu))))

def rootsF (o : Fin m) (p : Fin m × Fin m) : Code (Anchors m) (Leads m) :=
  .tab ![.addr p.1,.addr p.2,pick o]

def roots (o : Fin m) : Code (Anchors m) (Leads m) :=
  seek (bothIn o) (rootsF o) (rootsF o (o,o))

def rootsW (m : ℕ) := m*m*24+12

theorem rootsF_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (r : Directory m)
    (τ : Fin n → Fin m) (o : Fin m) (p : Fin m × Fin m) :
    Cost g (rootsF o p) (anchors E r τ) ![p.1,p.2,r.2 o] 12 0 := by
  have hl := Peek.fst (A := Network m) (B := Mask m) g (Bag.matrix E,r.2) (included (Set.range τ))
  have hu := (hl.right.cost (low_track g r.2)).get o
  have hb (i : Fin 3) : Cost g (![.addr p.1,.addr p.2,pick o] i)
      (anchors E r τ) (![p.1,p.2,r.2 o] i) 2 0 := by
    fin_cases i
    · exact (Cost.addr g _ _).weaken (by decide) le_rfl
    · exact (Cost.addr g _ _).weaken (by decide) le_rfl
    · exact hu
  have hc := Cost.table (A := Anchors m) (I := Fin 3) (B := AddrV m)
    (p := ![.addr p.1,.addr p.2,pick o]) (v := ![p.1,p.2,r.2 o]) hb
  rw [Fintype.card_fin] at hc
  exact hc

def Suitable (E : Fin m → Fin m → Prop) (τ : Fin n → Fin m) (x : Fin 3 → Fin m) :=
  Bag.Roots E (x 0) (x 1) (x 2) ∧ ∃ i j k, τ i = x 0 ∧ τ j = x 1 ∧ τ k = x 2

theorem roots_ok (g : Gauge K) (hr : Lists r τ) (ho : o.val = 0) (hg : Graph E)
    (ht : Naji.Prime (Bag.induce E τ)) (hi : Function.Injective τ) :
    Yields g (roots o) (anchors E r τ) (Suitable E τ) (rootsW m) 0 := by
  have hn : 0 < n := by have h := ht.large; simp at h; omega
  let k := (⟨0,hn⟩ : Fin n)
  have hk : τ k = r.2 o := by rw [←hr.slots,show k.castLE hr.le = o from Fin.ext ho.symm]
  have hh : ∃ p, Two E τ (r.2 o) p := by
    obtain ⟨i,he⟩ := ht.has k
    obtain ⟨j,_,hne,hj⟩ := ht.other k i (ht.ne he)
    rw [←hk]
    exact ⟨(τ j,τ i),⟨j,rfl⟩,⟨i,rfl⟩,hi.ne hne,hg.symm hj,hg.symm he⟩
  have he : Fintype.card (Fin m × Fin m) = m*m := by simp
  rw [rootsW,←he]
  refine Yields.seek (bothIn_ok g E r τ o) (fun p hp => ⟨_,rootsF_ok g E r τ o p,?_⟩)
    (fun e => by obtain ⟨p,hp⟩ := hh; exact (e p hp).elim)
  obtain ⟨⟨i,he⟩,⟨j,hj⟩,hne,hx,hy⟩ := hp
  have hd := Bag.Rigid.of_prime ht
    (show i ≠ j from fun e => hne (he.symm.trans ((congrArg τ e).trans hj)))
    (show i ≠ k from fun e => hg.ne hx (he.symm.trans ((congrArg τ e).trans hk)))
    (show j ≠ k from fun e => hg.ne hy (hj.symm.trans ((congrArg τ e).trans hk)))
  rw [he,hj,hk] at hd
  exact ⟨⟨hg,hx,hy,hne,hd⟩,i,j,k,he,hj,hk⟩

end Rank2.Internal.Sack.Spin
