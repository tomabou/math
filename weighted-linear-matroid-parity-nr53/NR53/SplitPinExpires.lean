import NR53.SplitPinLife
import NR53.RapidLink

/-! Two stored prefix counters tell whether a pivot ever stopped representing itself. Every buried live length is positive. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Front Wedge Wedge.Spin Rapid
open scoped Classical
variable {F : Type} [Field F] {n q l m u b c e : ℕ} {z : Layer F}
  {i j k : Fin n} {a p s π : Fin n → ℤ} {h : Fin n → Pile F} {d : Plate F n}
  {L : Set (Fin n)} {P : FamilyOut F (Fin n)} {x y : Pile F} {ι : Type*}
open Front.Pile

def away (x : Pile F) : ℤ :=
  let a := prefixAt x x.2.1
  (a.1:ℤ)-a.2.1

theorem away_pop (u : Sums b x) (m : 0 < x.2.1) :
    away x = away (Pile.pop x) + if (top x).2.1 = b then 0 else ((top x).1:ℤ) := by
  unfold away
  rw [u.head m]
  dsimp only
  split_ifs <;> omega

theorem away_le (u : Sums b x) (t : q ≤ x.2.1) : away (sliceAt x q) ≤ away x := by
  induction q generalizing x with
  | zero => rw [slice_zero]
  | succ q ih =>
    have p : q ≤ (Pile.pop x).2.1 := by simp only [Pile.pop];omega
    rw [slice_step,away_pop u (by omega)]
    exact (ih u.pop p).trans (le_add_of_nonneg_right (by split <;> simp))

theorem self_iff (u : Sums b x) (w : TrueBelow x) (p : q < x.2.1) :
    Stays x b q ↔ away x = away (sliceAt x q) := by
  induction q generalizing x with
  | zero => rw [slice_zero,still_zero];simp [p]
  | succ q ih =>
    have m : 0 < x.2.1 := by omega
    have t : q < (Pile.pop x).2.1 := by simp only [Pile.pop];omega
    rw [still_next,ih u.pop (w.pop m).below t,away_pop u m,slice_step]
    by_cases g : (top x).2.1 = b
    · simp [g]
    have a : (top x).1 ≠ 0 := mt (w (x.2.1-1) (by omega)).mp (by omega)
    have h := away_le u.pop t.le
    rw [ite_eq_right g]
    exact iff_of_false (fun e => g e.1) (by omega)

/-! Implement the change test using two height guards, an ownership prefix, and one old pivot. -/
section

abbrev Query (F : Type) := Pile F × Pile F × ℕ

def test (a : Query F) (q : ℕ) :=
  decide (q < a.1.2.1) && decide (q < a.2.1.2.1) &&
    decide (away a.2.1 ≤ away (sliceAt a.2.1 q)) &&
    decide (lastPin a.1 a.2.2 q = a.2.2)

def wake (a : Query F) := Bisect.boundary (fun q => !test a q) a.1.2.1

theorem decision (a : Sums b y) (v : TrueBelow y) :
    test (x,y,b) q = true ↔ q < x.2.1 ∧ Stays y b q ∧ lastPin x b q = b := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨c,g⟩,t⟩,w⟩
    exact ⟨c,(self_iff a v g).mpr (t.antisymm (away_le a g.le)),w⟩
  rintro ⟨c,g,w⟩
  exact ⟨⟨⟨c,g.1⟩,((self_iff a v g.1).mp g).le⟩,w⟩

variable [DecidableEq F]

theorem paid_wake (a : ι → Query F) :
    Paid F a (fun i => wake (a i)) (fun i => (logFactor (a i).1.2.1:ℝ)) := by
  have u := Fixed.var (F:=F) (X:=Query F)
  have r := Fixed.var (F:=F) (X:=Query F × ℕ)
  have p := r.fst.snd.fst
  have t := fixed_slice p r.snd
  have b := prefix_cost p p.snd.fst
  have c := prefix_cost t t.snd.fst
  have h := (b.fst.asInt.minus b.snd.fst.asInt).le (c.fst.asInt.minus c.snd.fst.asInt)
  have z := (fixed_pin r.fst.fst r.fst.snd.snd r.snd).eq r.fst.snd.snd
  have m := (((r.snd.lt r.fst.fst.snd.fst).both (r.snd.lt p.snd.fst)).both h).both z
  have k := Bisect.paid (a:=a) (f:=fun i q => !test (a i) q)
    (T:=fun _ => 1) (fun _ => le_rfl) u.fst.snd.fst
    (m.neg.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  exact k

end

/-! Any live pointer at an inner layer names a member of the current cell. Its first child is fixed by membership. -/
theorem within_cell (g : Shelf s p h j L P) (w : Past h π p j L) (a : i ∈ L)
    (t : q < (h i).2.1) (r : lastPin (h i) j.val q = k.val) : k ∈ L := by
  induction q generalizing j i p h L P with
  | zero =>
    change j.val = k.val at r
    exact Fin.ext r ▸ g.held
  | succ q ih =>
    cases g with
    | flat _ _ b _ => have := (w i a).1.head.mp (b i a);omega
    | @high _ _ _ _ _ d t₀ e _ m l y f u c _ =>
      let z := d.pin i
      have v := u.child i a
      have e₀ := f.from_old i a
      have y₀ : q < (d.old i).2.1 := by
        rw [e₀.height]
        simp only [Pile.pop]
        omega
      rw [pin_step,f.head i a,← e₀.pin y₀.le] at r
      exact u.subset _ v (ih (c _ v) (w.previous f u l y v) (show i ∈ d.cell z from rfl) y₀ r)

/-! An endpoint test on one member suffices when the pivot itself keeps its name throughout the interval. -/
theorem follow (g : Shelf s p h j L P) (w : Past h π p j L) (a : i ∈ L)
    (t : q < (h i).2.1) :
    Stays (h i) j.val q ↔ Stays (h j) j.val q ∧ lastPin (h i) j.val q = j.val := by
  induction q generalizing j i p h L P with
  | zero =>
    have m : 0 < (h j).2.1 :=
      Nat.pos_of_ne_zero (fun b => t.ne' ((w i a).1.head.mp ((g.size i a).trans ((w j g.held).1.head.mpr b))))
    simp [still_zero,t,m,lastPin]
  | succ q ih =>
    cases g with
    | flat _ _ b _ => have := (w i a).1.head.mp (b i a);omega
    | @high _ _ _ _ _ d t₀ e _ _ l y f u c _ =>
      have v := u.child i a
      have b := f.from_old i a
      have r := f.from_old j e
      have k : q < (d.old i).2.1 := by rw [b.height];simp only [Pile.pop];omega
      have z : lastPin (d.old i) (d.pin i).val q = j.val → d.pin j = d.pin i :=
        fun t => within_cell (k:=j) (j:=d.pin i) (L:=d.cell (d.pin i)) (c _ v) (w.previous f u l y v) (show i ∈ d.cell (d.pin i) from rfl) k t
      rw [still_next,still_next,pin_step,f.head i a,f.head j e,← b.pin k.le,
        ← stays_move (q:=q) (b:=j.val) b,← stays_move (q:=q) (b:=j.val) r]
      by_cases m : d.pin i = j
      · have p₀ : d.pin j = j := by have t := v.2; rw [m] at t; exact t
        have h₀ := ih (c _ v) (w.previous f u l y v) (show i ∈ d.cell (d.pin i) from rfl) k
        rw [m] at h₀
        simp only [p₀,m,true_and,h₀]
      simp only [Fin.val_inj,m,false_and]
      exact iff_of_false id (fun r => m ((z r.2).symm.trans r.1.1))

/-! On every live axis, a single binary search computes the exact first depth with a changed parent or no remaining level. -/
theorem expired (g : Good n z) (a : active z i.val = true) :
    let b := z.1.2.1 i.val
    wake (z.2.2 i.val,z.2.2 b,b) = life (z.2.2 i.val) b := by
  obtain ⟨A,p,h,S,T,s,π,r,l,w⟩ := g.shelves
  have m := (r.active_iff i).mp a
  let j := A i
  have u := l j m.1
  have e : A j = j := u.held
  have v := r.old j (by rw [e];exact m.1)
  have b : TrueBelow (z.2.2 j.val) := by
    intro k c
    rw [v.cells k c]
    exact (w _ m.1 j e).1.below k (by rwa [← v.height])
  dsimp only
  rw [r.head i m.1,wake]
  apply Postorder.Split.Pages.Compressed.at_first (life_le ..)
  intro q
  rw [Bool.not_eq_true',← Bool.not_eq_true,decision (g.sums j) b,← not_lt,living]
  apply not_congr
  by_cases t : q < (z.2.2 i.val).2.1
  · have f := r.old i m.1
    rw [and_iff_right t,stays_move v,stays_move f,f.pin t.le]
    exact (follow u (w _ m.1) (show i ∈ part A j from rfl) (t.trans_eq f.height)).symm
  exact iff_of_false (fun y => t y.1) (fun y => t y.1)

theorem active_pin (g : Good n z) {o : ℕ} (l : o < n) (a : active z o = true) :
    z.1.2.1 o < n ∧ active z (z.1.2.1 o) = true ∧ z.1.2.1 (z.1.2.1 o) = z.1.2.1 o := by
  obtain ⟨A,p,h,S,T,s,π,r,u,w⟩ := g.shelves
  let i : Fin n := ⟨o,l⟩
  have m := (r.active_iff i).mp a
  let j := A i
  have b := u j m.1
  have e : A j = j := b.held
  have t : A j ∈ S := e.symm ▸ m.1
  have y : 0 < (h j).2.1 := by
    apply Nat.pos_of_ne_zero
    intro q
    exact m.2.ne' ((w _ m.1 i rfl).1.head.mp ((b.size i rfl).trans ((w _ m.1 j e).1.head.mpr q)))
  change z.1.2.1 i.val < n ∧ active z (z.1.2.1 i.val) = true ∧ z.1.2.1 (z.1.2.1 i.val) = z.1.2.1 i.val
  rw [r.head i m.1]
  exact ⟨j.isLt,(r.active_iff j).mpr ⟨t,y⟩,(r.head _ t).trans (congrArg Fin.val e)⟩

end NR53.Phys.Reader.Collect.Splitter
