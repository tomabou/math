import NR15.Tier.SrRead

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Archive
open NR53 NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Phys.Reader.Collect.Balance Roll Finset Matrix
open NR53.Front NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Branched NR53.Branched.Reduce NR53.Repair.Actual
open scoped Classical
variable {F : Type} [Field F] {n a k m e j q b p : ℕ}
  {z : Roll.Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}
open NR53.Branched.Refill
variable [DecidableEq F] {labels : Mem ℕ} {fees : Mem ℤ}

def reconsider (j : ℕ) (m : Bool × Pile F) :=
  if m.1 then foot (Pile.top m.2).2.1 (Pile.pop m.2) else foot j m.2

theorem reinstalled (x : Front.Data F) (u : MapData F) (k i : ℕ)
    (d : i < x.1.1) (b : TrueDepth h) :
    reconsider (pinAt x u i) (install (blocked x u) x u k i h) = foot (x.2.1 i) h := by
  by_cases e : wideAt u i
  · rw [Front.install,ite_eq_left e]
    by_cases p : blocked x u (pinAt x u i)
    · rw [ite_eq_left p]
      exact foot_add h k (x.2.1 i) (factorAt u i) x i (pinAt x u i)
    rw [ite_eq_right p]
    have t : x.2.1 i = pinAt x u i := by
      by_contra g
      exact p ((scatter_at _ _ _).mpr ⟨i,d,by simp only [badMark,g,false_and,ite_false]⟩)
    rw [t]
    rfl
  rw [Front.install,ite_eq_right e,show pinAt x u i = x.2.1 i by simp [pinAt,e]]
  by_cases t : rateAt u i = 0
  · rw [ite_eq_left t];rfl
  rw [ite_eq_right t,reconsider]
  split
  next g =>
    have m : 0 < h.1 := by simp only [Bool.and_eq_true,decide_eq_true_eq] at g;exact g.1
    have v : 0 < h.2.1 := Nat.pos_of_ne_zero (mt b.head.mpr m.ne')
    exact foot_pop (j:=x.2.1 i) (h:=Pile.resize h (h.1-k)) v
  · rfl

variable {x : Cabinet F}
theorem foot_hop (p : TrueDepth (x.2 j)) (v : j < cols x) :
    foot (pins (hopBack x) j) ((hopBack x).2 j) = foot (pins x j) (x.2 j) := by
  let a := x.1.1.1.1
  let c := contact x
  let k := elapsed x
  let w := climb x
  let m := w.2 j
  have t : m = install (blocked a c) a c k j (x.2 j) :=
    tab_in (false,blankPile F) (fun i => Front.install (Front.blocked a c) a c k i (x.2 i)) v
  have u : w.1.1.1.1.2.1 j = pinAt a c j := tab_in 0 (pinAt a c) v
  have b : pins (hopBack x) j = fromPin w.1.1.1.1 w.2 j := tab_in 0 (fromPin w.1.1.1.1 w.2) v
  have l : (hopBack x).2 j = popAt w.2 j := tab_in (blankPile F) (popAt w.2) v
  rw [b,l,fromPin,popAt,u]
  change foot (if m.1 then _ else _) (if m.1 then _ else _) = _
  rw [← reinstalled a c k j v p,← t,reconsider]
  split <;> rfl

end NR15.Small.Screen.Archive

