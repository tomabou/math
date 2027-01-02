import NR53.GateCover
import NR53.FlagScan

/-! Raw rectangular input with two externally numbered gates. Both pair slots are reserved even when one or both tests are on the row side. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
open Matrix Finset Skew Skew.Fan Rack Ordinary

section
variable {F I A H P : Type} [Field F]
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F} {ρ : Bool → Bool}
  {Q : Set Bool} {X : Set I}

abbrev Panel (F : Type) := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × Grid F ×
  Mem (ℕ × Bool × ℕ) × Mem ℕ × Mem (Bool × ℕ)
namespace Panel

def a (z : Panel F) := z.1.1
def h (z : Panel F) := z.1.2.1
def c (z : Panel F) := z.1.2.2
def r (z : Panel F) := z.2.1.1
def t (z : Panel F) := z.2.1.2
def data (z : Panel F) := z.2.2.1
def shared (z : Panel F) := z.2.2.2.1
def ordinary (z : Panel F) := z.2.2.2.2.1
def gates (z : Panel F) := z.2.2.2.2.2

def cell (z : Panel F) (i j : ℕ) :=
  if i<4 then (if i=j then (1:F) else 0) else
  if j<4 then 0 else z.data (i-4) (j-4)

def grid (z : Panel F) := rectangle (z.r+4) (z.t+4) z.cell
def share (z : Panel F) (i : ℕ) := (4+(z.shared i).1,(z.shared i).2)

def unitId (z : Panel F) (k : ℕ) :=
  if (z.gates k).1 then 4+(z.gates k).2 else 2*k

def pureId (z : Panel F) (i : ℕ) :=
  if i < 2*z.c then 4+z.ordinary i else
    let j := i - 2*z.c
    let k := j/2
    if j%2 = 0 then (if (z.gates k).1 then 2*k+1 else 4+(z.gates k).2) else 2*k

def loom (z : Panel F) : Loom F :=
  ((z.a,z.h,z.c+2,2),z.grid,tab (0,false,0) z.a z.share,
    tab 0 (2*(z.c+2)) z.pureId,tab 0 2 z.unitId)

def bits : Fin 2 ≃ Bool :=
  ⟨fun i => decide (i.val=1),fun b => ⟨leg b,by cases b <;> decide⟩,
    fun i => by fin_cases i <;> rfl,fun b => by cases b <;> rfl⟩

def pairs (z : Panel F) : Fin z.loom.c ≃ (Fin z.c ⊕ Bool) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) bits)

theorem pure (z : Panel F) (i : Fin z.c) : (z.pairs.symm (.inl i)).val = i.val := rfl
theorem extra (z : Panel F) (k : Bool) :
    (z.pairs.symm (.inr k)).val = z.c+leg k := rfl

theorem label (k : Bool) : leg k < 2 := by cases k <;> decide

theorem units (z : Panel F) :
    ∃ u : ↥(loose z.loom.r z.loom.k) ≃ Bool, ∀ i, i.val.val - 2*z.loom.k = leg (u i) := by
  let f : ↥(loose z.loom.r z.loom.k) → Fin 2 := fun i =>
    ⟨i.val.val-2*z.loom.k,by
      have g : i.val.val < 2*z.loom.k+2 := i.val.isLt
      omega⟩
  have p : Function.Injective f := by
    intro i j e
    have b : i.val.val - 2*z.loom.k = j.val.val - 2*z.loom.k := congrArg Fin.val e
    have u := single.mp i.property
    have v := single.mp j.property
    exact Subtype.ext (Fin.ext (by omega))
  have q : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨p,by rw [Fintype.card_coe,Loom.loose_count,Fintype.card_fin]; rfl⟩
  refine ⟨(Equiv.ofBijective f q).trans bits,fun i => ?_⟩
  exact (congrArg Fin.val (bits.symm_apply_apply (f i))).symm

end Panel

end

/-! Charge the grid fill, expanded candidate records, two gate positions and token arrays to their scalar operations. -/
namespace Panel
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {x : I → Panel F} {T : I → ℝ}

section

def fee (z : Panel F) : ℝ :=
  ((z.r:ℝ)+4) * ((z.t:ℝ)+4) + HI.runTime z.loom.baseInput

omit [DecidableEq F] in
theorem cover (x : I → Panel F) (i : I) :
    HI.runTime (x i).loom.baseInput ≤ fee (x i) :=
  le_add_of_nonneg_left (by positivity)

omit [DecidableEq F] in
theorem room (x : I → Panel F) (i : I) :
    ((x i).r+4:ℕ) ≤ (fee (x i)) ∧ ((x i).t+4:ℕ) ≤ fee (x i) ∧
      (((x i).r+4:ℕ):ℝ)*((x i).t+4:ℕ) ≤ fee (x i) := by
  have v : 0 ≤ HI.runTime (x i).loom.baseInput := Nat.cast_nonneg _
  simp only [Nat.cast_add,Nat.cast_ofNat,fee]
  have g := Nat.cast_nonneg (α:=ℝ) (x i).r
  have d := Nat.cast_nonneg (α:=ℝ) (x i).t
  constructor
  · nlinarith
  constructor <;> nlinarith

omit [DecidableEq F] in
theorem baseline (x : I → Panel F) : Budget (fee ∘ x) := fun i =>
  (HI.load_bound (fun j => (x j).loom.state)).budget i |>.trans (cover x i)

omit [DecidableEq F] in
theorem size (x : I → Panel F) (i : I) :
    ((2*(x i).loom.p:ℕ):ℝ) ≤ fee (x i) :=
  ((HI.load_bound (fun j => (x j).loom.state)).cols i).trans (cover x i)

theorem charged_grid (x : I → Panel F) : Paid F x (grid ∘ x) (fee ∘ x) := by
  have w := Fixed.var (F:=F) (X:=Panel F)
  have y := Fixed.var (F:=F) (X:=(Panel F × ℕ) × ℕ)
  have m := (y.fst.fst.snd.snd.fst.get (y.fst.snd.dec (.num 4))).get (y.snd.dec (.num 4))
  have v := Fixed.by_test (y.fst.snd.lt (.num 4))
    (Fixed.by_test (y.fst.snd.eq y.snd) (.lit 1) (.lit 0))
    (Fixed.by_test (y.snd.lt (.num 4)) (.lit 0) m)
  exact (w.snd.fst.fst.inc (.num 4)).payRect (w.snd.fst.snd.inc (.num 4)) v x
    (baseline x) (room x)

theorem fixed_pure : Fixed F (fun w : Panel F × ℕ => w.1.pureId w.2) := by
  have v := Fixed.var (F:=F) (X:=Panel F × ℕ)
  have b := (Fixed.num 2).times v.fst.fst.snd.snd
  have y := v.fst.snd.snd.snd.snd
  have j := v.snd.dec b
  have k := j.quot (.num 2)
  have a := (Fixed.num 2).times k
  have h := y.snd.get k
  exact .by_test (v.snd.lt b) ((Fixed.num 4).inc (y.fst.get v.snd))
    (.by_test ((j.rem (.num 2)).eq (.num 0))
      (h.fst.branch (a.inc (.num 1)) ((Fixed.num 4).inc h.snd)) a)

end

/-! The expanded two-unit pair problem and its chosen exchange are computed from the same raw panel. -/
theorem paid_loom (x : I → Panel F) : Paid F x (loom ∘ x) (fee ∘ x) := by
  have b := baseline x
  have l := Fixed.var (F:=F) (X:=Panel F)
  have v := Fixed.var (F:=F) (X:=Panel F × ℕ)
  have a := l.fst.fst
  have h := l.fst.snd.fst
  have c := l.fst.snd.snd.inc (.num 2)
  have r := v.fst.snd.snd.snd.fst.get v.snd
  have d := (Fixed.num 0).pair ((Fixed.bit false).pair (.num 0)) (F:=F) (X:=Panel F)
  have p := a.payTab d (((Fixed.num 4).inc r.fst).pair r.snd) x b (fun i =>
    (Nat.cast_le.mpr (show (x i).a ≤ 2*(x i).loom.p by
      change _ ≤ 2*((x i).loom.b+((x i).h+((x i).a+((x i).c+2))))
      omega)).trans (size x i))
  have q := ((Fixed.num 2).times c).payTab (.num 0) fixed_pure x b (fun i =>
    (Nat.cast_le.mpr (show 2*((x i).c+2) ≤ 2*(x i).loom.p by
      change _ ≤ 2*((x i).loom.b+((x i).h+((x i).a+((x i).c+2))))
      omega)).trans (size x i))
  have t := v.fst.snd.snd.snd.snd.snd.get v.snd
  have j := (Fixed.num 2).payTab (.num 0)
    (t.fst.branch ((Fixed.num 4).inc t.snd) ((Fixed.num 2).times v.snd)) x b
    (fun i => (Nat.cast_le.mpr (show 2 ≤ (x i).r+4 by omega)).trans (room x i).1)
  exact ((a.pair (h.pair (c.pair (.num 2)))).paid x b).pair
    ((charged_grid x).pair (p.pair (q.pair j)))

theorem paid_reply (x : I → Panel F) :
    Paid F x (fun i => ((x i).loom,(x i).loom.one)) (fee ∘ x) :=
  (paid_loom x).pair ((paid_loom x).seq ((Loom.paid_one (loom ∘ x) (fun _ => rfl)).mono
    (cover x)))

/-! Return just the success bit and the two original masks. Deciding whether the output consumed both units is charged even in the negative case. -/
abbrev Reply := Bool × Mem Bool × Mem Bool

def decode (c a k : ℕ) (y : Answer) : Reply :=
  (!flagged (2*k+2) y.2,tab false c (fun i => y.1 (k+a+i)),
    tab false a (fun i => y.1 (k+i)))

def answer (z : Panel F) := decode z.c z.a z.loom.k z.loom.one

theorem paid_k (x : I → Panel F) :
    Paid F x (fun i => (x i).loom.k) (fee ∘ x) := by
  have v := Fixed.var (F:=F) (X:=Loom F)
  have w := Fixed.var (F:=F) (X:=Loom F × ℕ)
  have m := (paid_loom x).seq (v.fst.fst.enumerate (w.fst.snd.snd.fst.get w.snd).snd.fst
    _ (baseline x) (fun i => (Nat.cast_le.mpr
      (show (x i).loom.a ≤ 2*(x i).loom.p by unfold Loom.p; omega)).trans (size x i)))
  exact (m.fst.pair (paid_loom x).fst.snd.fst).thenFixed
    (Fixed.left.inc Fixed.right) (baseline x)

theorem paid_answer (F : Type) [Field F] [DecidableEq F] (x : I → Panel F) :
    Paid F x (answer ∘ x) (fee ∘ x) := by
  let J := ℕ × ℕ × ℕ × Answer
  have v := Fixed.var (F:=F) (X:=J)
  have w := Fixed.var (F:=F) (X:=J × ℕ)
  have l := Fixed.var (F:=F) (X:=Panel F)
  have b := baseline x
  have p := ((l.fst.snd.snd.pair l.fst.fst).paid x b)
  have q := p.fst.pair (p.snd.pair ((paid_k x).pair (paid_reply x).snd))
  have h := (((Fixed.num 2).times v.snd.snd.fst).inc (.num 2)).flagged
    (w.fst.snd.snd.snd.snd.get w.snd) (fun i => ((x i).c,(x i).a,(x i).loom.k,(x i).loom.one))
    b (fun i => ((HI.load_bound (fun j => (x j).loom.state)).rows i).trans (cover x i))
  have y := w.fst.snd.snd
  have c := v.fst.payTab (.bit false)
    (y.snd.fst.get ((y.fst.inc w.fst.snd.fst).inc w.snd)) (fun i => ((x i).c,(x i).a,(x i).loom.k,(x i).loom.one)) b (fun i =>
      (Nat.cast_le.mpr (show (x i).c ≤ 2*(x i).loom.p by
        change _ ≤ 2*((x i).loom.b+((x i).h+((x i).a+((x i).c+2)))); omega)).trans (size x i))
  have a := v.snd.fst.payTab (.bit false)
    (y.snd.fst.get (y.fst.inc w.snd)) (fun i => ((x i).c,(x i).a,(x i).loom.k,(x i).loom.one)) b (fun i =>
      (Nat.cast_le.mpr (show (x i).a ≤ 2*(x i).loom.p by
        change _ ≤ 2*((x i).loom.b+((x i).h+((x i).a+((x i).c+2)))); omega)).trans (size x i))
  exact q.seq ((h.thenFixed Fixed.var.neg b).pair (c.pair a))

end Panel

/-! Scalar construction of the lifted format. The four extra indices on each side implement at most two forced column gates. No implicit square matrix of the larger dimension is needed. -/
section
variable {F I A H P : Type} [Field F]
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F} {ρ : Bool → Bool}
  {Q : Set Bool} {X : Set I}
namespace Panel
variable {z : Panel F} {d : Fan I (Fin z.a) (Fin z.h)} {f : Fin z.c × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ}

section

structure Layout (z : Panel F) (d : Fan I (Fin z.a) (Fin z.h)) (f : Fin z.c × Bool → I)
    (row : Bool ⊕ I → Bool) (num : Bool ⊕ I → ℕ) (B : Matrix (Bool ⊕ I) (Bool ⊕ I) F) : Prop where
  pure_inj : Function.Injective f
  separate : ∀ j k, d.pos j ≠ f k
  side : ∀ j, row (.inr (d.pos j)) = d.row j
  recs : ∀ j : Fin z.a, z.shared j.val =
    (num (.inr (d.pos j)),d.row j,2*(d.side j).1.val+leg (d.side j).2)
  direct : ∀ i : Fin z.c, ∀ b, row (.inr (f (i,b))) = false ∧
    z.ordinary (2*i.val+leg b) = num (.inr (f (i,b)))
  test : ∀ i, z.gates (leg i) = (row (.inl i),num (.inl i))
  left : ∀ i, row i = true → num i < z.r
  right : ∀ i, row i = false → num i < z.t
  zero : ∀ i j, row i = row j → B i j = 0
  grid : ∀ i j, row i = true → row j = false → z.data (num i) (num j) = B i j

def liftSide (row : Bool ⊕ I → Bool) : Place I → Bool
  | .inl i => row i
  | .inr (_,b) => !b

def idx (k : Bool × Bool) := 2*leg k.1+leg k.2

def liftNum (num : Bool ⊕ I → ℕ) : Place I → ℕ
  | .inl i => 4 + num i
  | .inr (k,_) => idx k

theorem idx_lt (k : Bool × Bool) : idx k < 4 := by
  rcases k with ⟨(_|_),(_|_)⟩ <;> decide

theorem idx_inj : Function.Injective idx := by
  rintro ⟨(_|_),(_|_)⟩ ⟨(_|_),(_|_)⟩ <;> decide

namespace Layout
variable (h : Layout z d f row num B)
include h

theorem sides (i j : Place I) (v : liftSide row i = liftSide row j) :
    relay (Bool × Bool) B i j = 0 := by
  rcases i with i|⟨k,b⟩ <;> rcases j with j|⟨l,c⟩
  · exact h.zero i j v
  · rfl
  · rfl
  · cases b <;> cases c <;> simp [liftSide,relay] at v ⊢

theorem entry (i j : Place I) (v : liftSide row i = true) (w : liftSide row j = false) :
    z.grid (liftNum num i) (liftNum num j) = relay (Bool × Bool) B i j := by
  have g : liftNum num i < z.r+4 := by
    rcases i with i|⟨k,b⟩
    · have := h.left i v; rw [liftNum]; omega
    · rw [liftNum]; have := idx_lt k; omega
  have l : liftNum num j < z.t+4 := by
    rcases j with j|⟨k,b⟩
    · have := h.right j w; rw [liftNum]; omega
    · rw [liftNum]; have := idx_lt k; omega
  rw [Panel.grid,rectangle_in _ g l]
  rcases i with i|⟨k,b⟩ <;> rcases j with j|⟨l,c⟩
  · simpa [cell,liftNum,relay] using h.grid i j v w
  · simp [cell,liftNum,relay,idx_lt]
  · have u : idx k ≠ 4+num j := by have := idx_lt k; omega
    simp [cell,liftNum,relay,idx_lt,u]
  · cases b <;> cases c <;> simp [liftSide,cell,liftNum,relay,idx_lt,idx_inj.eq_iff] at v w ⊢

variable [Fintype I] [DecidableEq I]

def format (h : Layout z d f row num B) : Format (Place I)
    (Key (Fin z.a) (Fin z.h)) F (relay (Bool × Bool) B) z.loom.2.1 :=
  ⟨liftSide row,liftNum num,z.loom.key,z.loom.key_inj,h.sides,h.entry⟩

end Layout

end

/-! Verification of each address read by the ordinary-pair reduction, for both gate orientations. -/
namespace Layout
variable (g : Layout z d f row num B)

include g

theorem records (j : Fin z.a) : z.loom.2.2.1 j.val =
    (liftNum num ((fan d).pos j),d.row j,2*(d.side j).1.val+leg (d.side j).2) := by
  change tab _ _ _ j.val = _
  rw [tab_in _ _ j.isLt,share,g.recs]
  rfl

theorem pure_entry (i : Fin z.loom.c) (b : Bool) :
    let l := place (row ∘ Sum.inl) f (.inl (z.pairs i,b))
    liftSide row l = false ∧ z.loom.2.2.2.1 (2*i.val+leg b) = liftNum num l := by
  have y : 2*i.val + leg b < 2*(z.c+2) := by
    have h' : i.val < z.c+2 := i.isLt
    have := label b
    omega
  change _ ∧ tab _ _ _ _ = _
  rw [tab_in _ _ y]
  obtain ⟨w,rfl⟩ := z.pairs.symm.surjective i
  rw [Equiv.apply_symm_apply]
  rcases w with i|k
  · have y : 2*i.val+leg b < 2*z.c := by have := label b; omega
    rw [pure,pureId,ite_eq_left y]
    exact ⟨(g.direct i b).1,congrArg (4+·) (g.direct i b).2⟩
  · rw [extra,pureId,ite_eq_right (by omega)]
    have e : 2*(z.c+leg k)+leg b-2*z.c=2*leg k+leg b := by omega
    rw [e]
    have r : (2*leg k+leg b)/2 = leg k := by have := label b; omega
    have s : (2*leg k+leg b)%2 = leg b := by have := label b; omega
    cases b <;> cases v : row (.inl k) <;>
      simp only [place,Function.comp_apply,v,Bool.false_eq_true,↓reduceIte,liftSide,
        liftNum,r,s,g.test,idx] <;> simp [leg]

theorem unit_entry (i : Bool) :
    let l := place (row ∘ Sum.inl) f (.inr i)
    liftSide row l = true ∧ z.loom.2.2.2.2 (leg i) = liftNum num l := by
  change _ ∧ tab _ _ _ _ = _
  rw [tab_in _ _ (label i),unitId,g.test]
  cases v : row (.inl i) <;> simp [place,liftSide,liftNum,v,idx,leg]

end Layout

/-! Coherence of the auxiliary numbering, the physical rectangular input and the ordinary witness decoder. -/
section
variable [Fintype I] [DecidableEq I]
namespace Layout
variable (g : Layout z d f row num B)

include g

omit [Fintype I] [DecidableEq I] in
theorem numbered : Nonempty (z.loom.Index (fan d)) := by
  apply Loom.indexed
  intro i
  exact (congrArg (fun v => v.2.1) (g.records i)).symm

omit [Fintype I] [DecidableEq I] in
theorem describe : ∃ (o : z.loom.Index (fan d))
    (a : ArrayFor (fan d) (Fin z.loom.c) z.loom.tray) (u : ↥(loose z.loom.r z.loom.k) ≃ Bool),
    Fits a z.pairs u (row ∘ Sum.inl) f ∧ Loom.Describes z.loom (fan d) o a g.format := by
  obtain ⟨o⟩ := g.numbered
  obtain ⟨u,h⟩ := units z
  let b : ((Fin z.loom.c × Bool) ⊕ ↥(loose z.loom.r z.loom.k)) ≃ Slot (Fin z.c) :=
    Equiv.sumCongr (Equiv.prodCongr z.pairs (Equiv.refl Bool)) u
  let a : ArrayFor (fan d) (Fin z.loom.c) z.loom.tray :=
    ⟨o.number,place (row ∘ Sum.inl) f ∘ b,
      (place_inj _ g.pure_inj).comp b.injective,fun i l => away _ g.separate i (b l)⟩
  refine ⟨o,a,u,⟨fun _ _ => rfl,fun _ => rfl⟩,
    rfl,rfl,g.side,g.records,g.pure_entry,?_⟩
  intro i
  rw [h]
  exact g.unit_entry (u i)

theorem solve [DecidableEq F] (b : Alt B) :
    (z.loom.left z.loom.one = ∅ ↔ ∃ L C, Valid B d f L C) ∧
    (z.loom.left z.loom.one = ∅ →
      Valid B d f (winners z.pairs (z.loom.pureChoices z.loom.one))
        (z.loom.picked z.loom.one)) := by
  obtain ⟨o,a,u,f,l⟩ := g.describe
  exact f.exact l rfl b

end Layout
end

/-! Interpret both returned masks in their original candidate spaces. -/
section

def mask (n : ℕ) (f : Mem Bool) : Set (Fin n) := {i | f i.val = true}

variable [DecidableEq F]

theorem success_iff (z : Panel F) :
    z.answer.1 = true ↔ z.loom.left z.loom.one = ∅ := by
  change (!flagged z.loom.r z.loom.one.2) = true ↔ _
  rw [Bool.not_eq_true',← Bool.not_eq_true,flagged_iff]
  constructor
  · intro h
    ext i
    have p : z.loom.one.2 i.val ≠ true := fun r => h ⟨i.val,i.isLt,r⟩
    change i ∈ univ.filter (fun j : Fin z.loom.r => z.loom.one.2 j.val) ↔ _
    simp [p]
  · rintro h ⟨i,v,r⟩
    have g : (⟨i,v⟩ : Fin z.loom.r) ∈ z.loom.left z.loom.one :=
      mem_filter.mpr ⟨mem_univ _,r⟩
    rw [h] at g
    exact notMem_empty _ g

theorem picked (z : Panel F) :
    z.loom.picked z.loom.one = mask z.a z.answer.2.2 := by
  ext i
  change z.loom.one.1 (z.loom.k+i.val) = true ↔
    tab false z.loom.a (fun j => z.loom.one.1 (z.loom.k+j)) i.val = true
  rw [tab_in _ _ i.isLt]

theorem choices (z : Panel F) :
    winners z.pairs (z.loom.pureChoices z.loom.one) = mask z.c z.answer.2.1 := by
  ext i
  change Sum.inl i ∈ z.pairs '' _ ↔
    tab false z.c (fun j => z.loom.one.1 (z.loom.k+z.a+j)) i.val = true
  rw [tab_in _ _ i.isLt]
  constructor
  · rintro ⟨j,p,l⟩
    have q : j = z.pairs.symm (.inl i) := z.pairs.eq_symm_apply.mpr l
    subst j
    exact p
  · exact fun q => ⟨_,q,z.pairs.apply_symm_apply _⟩

end

/-! P.26 two-terminal subroutine. The very same charged execution returns a witness when one exists and a negative decision otherwise. -/
section

def Correct (z : Panel F) (y : Reply) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (d : Fan I (Fin z.a) (Fin z.h))
    (f : Fin z.c × Bool → I) (row : Bool ⊕ I → Bool) (num : Bool ⊕ I → ℕ)
    (B : Matrix (Bool ⊕ I) (Bool ⊕ I) F),
    Layout z d f row num B → Alt B →
    (y.1 = true ↔ ∃ L C, Valid B d f L C) ∧
    (y.1 = true → Valid B d f (mask z.c y.2.1) (mask z.a y.2.2))

variable [DecidableEq F]

theorem correct (z : Panel F) : Correct z z.answer := by
  intro I _ _ d f row num B g w
  rw [success_iff,← choices,← picked]
  exact g.solve w

end

end Panel
end

end NR53.Force
