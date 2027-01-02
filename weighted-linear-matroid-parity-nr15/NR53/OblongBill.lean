import NR53.OblongRank
import NR53.FastElimination
import NR53.PriorityTree
import NR53.Priority

/-! Use a monotone dimension condition throughout the row subdivision and allow a factor two for the padded root. -/
set_option autoImplicit false
namespace NR53.Oblong
open Finset

section
variable {F : Type} [Field F] [DecidableEq F] {q h R : ℕ} {s : ℝ} {I : Type*}
  {n t : I → ℕ} {A B : I → Grid F}

structure Aspect (a b : ℕ) (s : ℝ) : Prop where
  pos : 0 < a
  low : a ≤ b
  high : b ≤ 2*a
  rate : 2 + a/(4*(b:ℝ)) < s

def fits (a b n t : ℕ) := n^b ≤ (4*t)^a

variable {a b u m k : ℕ}

theorem Aspect.gt (d : Aspect a b s) : 2 < s :=
  lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) d.rate

theorem fits_less {v w : ℕ} (x : fits a b m k) (h : v ≤ m) (t : k ≤ w) : fits a b v w :=
  (Nat.pow_le_pow_left h _).trans (x.trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ t) _))

theorem Aspect.entry (d : Aspect a b s) (x : m^b ≤ k^a) : fits a b (2*m) k := by
  unfold fits
  rw [mul_pow,mul_pow,show (4:ℕ)=2^2 by decide,← pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) d.high) x

theorem Aspect.tile_width (d : Aspect a b s) (z : 2 ≤ u)
    (l : 0 < m) (x : fits a b m k) :
    width (u^a) (u^b) m ≤ (u^b*4)*k := by
  have q := z.trans (Nat.le_self_pow d.pos.ne' _)
  apply (Nat.pow_le_pow_iff_left d.pos.ne').mp
  unfold width
  set j := Nat.clog (u^a) m
  calc
    _ = ((u^a)^j)^b := by simp only [← pow_mul]; ring_nf
    _ ≤ (u^a*m)^b := Nat.pow_le_pow_left (pad_side q l) _
    _ = (u^b)^a * m^b := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm a b]
    _ ≤ _ := (Nat.mul_le_mul_left _ x).trans_eq (by rw [← mul_pow,← mul_assoc])

theorem Aspect.product (d : Aspect a b s) (x : I → Job F) (t : I → ℕ)
    (hn : ∀ i, 0 < (x i).1.1) (hw : ∀ i, (x i).1.1 ≤ t i)
    (m : ∀ i, (x i).1.2 = (x i).1.1)
    (z : ∀ i, fits a b (x i).1.1 (t i)) :
    Paid F (fun i => (x i,t i)) (fun i => NR53.wide (x i) (t i))
      (fun i => wideTime s (x i).1.1 (t i)) := by
  obtain ⟨u,R,g,⟨f⟩,r⟩ := witness F d.pos d.low d.rate
  have q := g.trans (Nat.le_self_pow d.pos.ne' _)
  exact f.cover q (Nat.pow_le_pow_right (by omega) d.low) d.gt.le r x t hn hw m
    (fun i => d.tile_width g (hn i) (z i))

end

/-! Perform each of the two elimination updates with the oblong product, with pivot gathering and output stacking charged. -/
section
variable {F : Type} [Field F] [DecidableEq F] {q h R : ℕ} {s : ℝ} {I : Type*}
  {α β : ℕ}
open Elim

theorem paid_reduce (P : Aspect α β s) (hs : 2 ≤ s)
    (n w t : I → ℕ) (X : I → Grid F) (A : I → Table F)
    (hn : ∀ i, 0 < n i) (ht : ∀ i, n i ≤ t i) (sz : ∀ i, fits α β (n i) (t i)) :
    Paid F (fun i => (((n i,w i,t i),X i),A i))
      (fun i => reduce (n i) (w i) (t i) (X i) (A i))
      (fun i => wideTime s (n i) (t i)) := by
  let a := fun i => (((n i,w i,t i),X i),A i)
  let T := fun i => wideTime s (n i) (t i)
  have budget := wide_budget hn ht hs
  have z := Fixed.var (F := F) (X := Args F × Table F)
  have u := Fixed.var (F := F) (X := ((Args F × Table F) × ℕ) × ℕ)
  have y := u.fst.fst
  have col := y.snd.fst.get u.snd
  have cell := Fixed.by_test (col.lt y.fst.fst.snd.fst)
    ((y.fst.snd.get u.fst.snd).get col) (Fixed.lit 0)
  have m := z.fst.fst.fst
  have get := Fixed.payRect m m cell a budget
    (fun i => wide_small (hn i) (ht i) hs)
  let job := fun i => ((n i,n i),coeff (n i) (w i) (X i) (A i),(A i).2)
  have src := Paid.input (F := F) (a := a) (T := T)
  have size := src.fst.fst.fst
  have pre : Paid F a (fun i => (job i,t i)) T :=
    ((size.pair size).pair (get.pair src.snd.snd)).pair src.fst.fst.snd.snd
  have prod := pre.seq (P.product job t hn ht (fun _ => rfl) sz)
  have v := Fixed.var (F := F) (X := Args F × Grid F)
  have r := Fixed.var (F := F) (X := ((Args F × Grid F) × ℕ) × ℕ)
  have x := r.fst.fst
  have diff := ((x.fst.snd.get r.fst.snd).get r.snd).sub ((x.snd.get r.fst.snd).get r.snd)
  apply ((src.fst.pair prod).seq (Fixed.payRect v.fst.fst.fst v.fst.fst.snd.snd diff _
    budget (fun i => wide_box (hn i) (ht i) hs))).congr
  intro i
  apply rectangle_congr
  intro j k hj hk
  dsimp only [a] at hj hk ⊢
  simp only [wide,job,rectangle_in _ hj hk]

theorem paid_bottom (P : Aspect α β s) (hs : 2 ≤ s)
    (n w t : I → ℕ) (X : I → Grid F) (A : I → Table F)
    (hn : ∀ i, 0 < n i) (ht : ∀ i, n i ≤ t i) (sz : ∀ i, fits α β (n i) (t i)) :
    Paid F (fun i => (((n i,w i,t i),X i),A i))
      (fun i => ((n i,w i,t i),
        reduce (n i) (w i) (t i) (lower (n i) (t i) (X i)) (A i)))
      (fun i => wideTime s (n i) (t i)) := by
  let T := fun i => wideTime s (n i) (t i)
  let a := fun i => ((n i,w i,t i),X i)
  have z := Fixed.var (F := F) (X := Args F)
  have r := Fixed.var (F := F) (X := (Args F × ℕ) × ℕ)
  have u := r.fst.fst
  have low := Fixed.payRect z.fst.fst z.fst.snd.snd
    ((u.snd.get (u.fst.fst.inc r.fst.snd)).get r.snd) a
    (wide_budget hn ht hs) (fun i => wide_box (hn i) (ht i) hs)
  have src := Paid.input (F := F) (a := fun i => (a i,A i)) (T := T)
  have arg := (src.fst.fst.pair (src.fst.seq low)).pair src.snd
  exact src.fst.fst.pair (arg.seq (paid_reduce P hs n w t _ A hn ht sz))

theorem paid_unite (P : Aspect α β s) (hs : 2 ≤ s)
    (n w t : I → ℕ) (A B : I → Table F)
    (hn : ∀ i, 0 < n i) (ht : ∀ i, n i + n i ≤ t i) (sz : ∀ i, fits α β (n i) (t i)) :
    Paid F (fun i => (((n i,w i,t i),A i),B i))
      (fun i => unite (n i) (w i) (t i) (A i) (B i))
      (fun i => wideTime s (n i+n i) (t i)) := by
  let T := fun i => wideTime s (n i+n i) (t i)
  let a := fun i => (((n i,w i,t i),A i),B i)
  have le := fun i => Nat.le_trans (Nat.le_add_right (n i) (n i)) (ht i)
  have red := (paid_reduce P hs n w t (fun i => (A i).2) B hn le sz).mono (U := T)
    (fun i => wide_mono (Nat.le_add_right _ _) hs)
  have src := Paid.input (F := F) (a := a) (T := T)
  have grid := ((src.fst.fst.pair src.fst.snd.snd).pair src.snd).seq red
  have prep := (src.fst.fst.pair (src.fst.snd.fst.pair grid)).pair src.snd
  exact prep.seq (paid_stack n w t _ B hn ht hs)

/-! Weighted pivot selection on the very same elimination tree. Both children inherit the aspect condition. -/
section
open Elim.Priced

section

structure Block (a b : ℕ) (F : Type) [Field F] [DecidableEq F] extends Priced.Node F where
  valid : fits a b toNode.n toNode.t

namespace Block
variable (x : Block α β F)

theorem shrink : fits α β x.half x.t :=
  fits_less x.valid x.half_le le_rfl

def lo : Block α β F := ⟨x.toNode.lo,x.shrink⟩
def hi : Block α β F := ⟨x.toNode.hi,x.shrink⟩

abbrev Branch (a b : ℕ) (F : Type) [Field F] [DecidableEq F] :=
  {x : Block a b F // 0 < x.d}

noncomputable def tree (a b : ℕ) (F : Type) [Field F] [DecidableEq F] (s : ℝ) :
    Fork (Block a b F) (Data F) (Table F) :=
  ⟨fun y => y.d,fun y => y.input,fun y => y.answer,fun y => y.time s,lo,hi⟩

theorem budget (hs : 2 ≤ s) :
    Budget (fun x : Block α β F => x.time s) := fun x => Instance.time_budget hs x.toInstance

theorem first_call (hs : 2 ≤ s) :
    Paid F (fun x : Branch α β F => x.val.input)
      (fun x => x.val.lo.input) (fun x => x.val.time s) := by
  have u := Paid.input (F := F) (a := fun x : Branch α β F => x.val.input)
    (T := fun x => x.val.time s)
  exact (u.fst.seq ((Instance.first_call hs).pull
    (fun x : Branch α β F => ⟨x.val.toInstance,x.property⟩))).pair u.snd

theorem second_call (P : Aspect α β s) (hs : 2 ≤ s) :
    Paid F (fun x : Branch α β F => (x.val.input,x.val.lo.answer))
      (fun x => x.val.hi.input) (fun x => x.val.time s) := by
  have a := Paid.input (F := F) (a := fun x : Branch α β F => (x.val.input,x.val.lo.answer))
    (T := fun x => x.val.time s)
  apply Paid.pair _ a.fst.snd
  apply ((a.fst.seq (first_call hs)).fst.pair a.snd).seq
  have h := paid_bottom P hs (fun x : Branch α β F => x.val.half) (fun x => x.val.w)
    (fun x => x.val.t) (fun x => x.val.X) (fun x => x.val.lo.answer)
    (fun x => x.val.hpos) (fun x => x.val.half_le.trans x.val.fit)
    (fun x => x.val.shrink)
  exact h.mono (fun x => wide_mono x.val.half_le hs)

theorem last_call (P : Aspect α β s) (hs : 2 ≤ s) :
    Paid F (fun x : Branch α β F => ((x.val.input,x.val.lo.answer),x.val.hi.answer))
      (fun x => x.val.answer) (fun x => x.val.time s) := by
  have a := Paid.input (F := F)
    (a := fun x : Branch α β F => ((x.val.input,x.val.lo.answer),x.val.hi.answer))
    (T := fun x => x.val.time s)
  have prep := (((a.fst.fst.seq (first_call hs)).fst.fst).pair a.fst.snd).pair a.snd
  apply prep.seq
  have h := paid_unite P hs (fun x : Branch α β F => x.val.half) (fun x => x.val.w)
    (fun x => x.val.t) (fun x => x.val.lo.answer) (fun x => x.val.hi.answer)
    (fun x => x.val.hpos) (fun x => (x.val.twice x.property).symm.le.trans x.val.fit)
    (fun x => x.val.shrink)
  exact (h.mono (U := fun x => x.val.time s) (fun x => by
    rw [← x.val.twice x.property]; exact le_rfl)).congr
      (fun x => (x.val.at_node x.property).symm)

theorem compiled (P : Aspect α β s) (hs : 2 < s) :
    Paid F (fun x : Block α β F => (x.input,x.d)) (fun x => x.answer) (fun x => x.time s) := by
  have z : Fixed F (fun _ : Data F => ((fun _ => (0:ℕ)),Formula.zeroGrid F) :
      Data F → Table F) := (Fixed.num 0).empty.pair (Fixed.lit 0).empty.empty
  refine (tree α β F s).implement (Instance.ratio hs) (budget hs.le) z ?_ ?_ ?_
    (first_call hs.le) (second_call P hs.le) (last_call P hs.le)
  · intro x hx
    exact ⟨Nat.sub_add_cancel hx,Nat.sub_add_cancel hx⟩
  · exact fun x hx => x.split s hx
  · let I := {x : Block α β F // x.d = 0}
    have h := Priced.paid_leaf (fun x : I => x.val.w) (fun x => x.val.t) (fun x => x.val.X)
      (fun x => x.val.v) (fun x => x.val.pos.trans_le x.val.fit) (fun x => x.val.hw) hs.le
    have g := h.congr (f := fun x => x.val.answer) (fun x => (x.val.at_zero x.property).symm)
    have e : (fun x : I => x.val.n) = (fun _ => 1) := by
      funext x; simp [Instance.n,x.property]
    change Paid F (fun x : I => (((x.val.n,x.val.w,x.val.t),x.val.X),x.val.v))
      (fun x => x.val.answer) (fun x => wideTime s x.val.n x.val.t)
    simp only [funext_iff.mp e]
    exact g

end Block

end

/-! Arbitrary positive input dimensions, including computation of the padded height. -/
theorem paid_eliminate (P : Aspect α β s) (hs : 2 < s)
    (n w t : I → ℕ) (X : I → Grid F) (v : I → Mem ℤ)
    (hn : ∀ i, 0 < n i) (hw : ∀ i, w i ≤ t i) (ht : ∀ i, n i ≤ t i)
    (y : ∀ i, (n i)^β ≤ (t i)^α) :
    Paid F (fun i => (((n i,w i,t i),X i),v i))
      (fun i => Priced.eliminate (v i) (n i) (w i) (t i) (X i))
      (fun i => wideTime s (n i) (t i)) := by
  let a := fun i => (((n i,w i,t i),X i),v i)
  let T := fun i => wideTime s (n i) (t i)
  have h := wide_budget hn ht hs.le
  have side (i : I) : 2^depth (n i) ≤ 2*n i := pad_side (by decide) (hn i)
  let task : I → Block α β F := fun i =>
    ⟨⟨⟨depth (n i),w i,t i+n i,rectangle (n i) (t i) (X i),
      (hw i).trans (Nat.le_add_right _ _),
      (side i).trans (by have := ht i; omega)⟩,v i⟩,
      fits_less (P.entry (y i)) (side i) (Nat.le_add_right _ _)⟩
  have u := Fixed.var (F := F) (X := Data F)
  have src := Paid.input (F := F) (a := a) (T := T)
  have y := Fixed.var (F := F) (X := (Data F × ℕ) × ℕ)
  have copy := Fixed.payRect u.fst.fst.fst u.fst.fst.snd.snd
    ((y.fst.fst.fst.snd.get y.fst.snd).get y.snd) a h
    (fun i => wide_box (hn i) (ht i) hs.le)
  obtain ⟨C,code⟩ := size_code F (by decide : 1 < 2) 1
  have dims := src.fst.fst.fst.seq (code.paid n (2*C) (T := T) (by
    intro i
    have e := (wide_box (hn i) (ht i) hs.le).1
    push_cast
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by unfold T; linarith [h i]) (Nat.cast_nonneg _)))
  have width := (u.fst.fst.snd.snd.inc u.fst.fst.fst).paid a h
  have pre : Paid F a (fun i => ((task i).input,(task i).d)) T :=
    (((dims.fst.fst.pair (src.fst.fst.snd.fst.pair width)).pair copy).pair src.snd).pair dims.snd
  obtain ⟨k,hk⟩ := double_bill hs.le
  exact pre.seq (((Block.compiled P hs).pull task).grow k
    (fun i => hk _ _ _ _ (side i) (by change t i+n i ≤ 2*t i; have := ht i; omega)))

end

end

end NR53.Oblong
