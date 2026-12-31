import NR53.ForceHeavy
import NR53.ForceChosen

/-! Constant-cost address transformations for both compressed coordinates and original identifiers. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
open Matrix Finset Skew Skew.Fan Rack Ordinary
namespace Heavy
variable {F : Type} [Field F]

section

abbrev Plan (F : Type) := Heavy F × Ids × Ids
variable [DecidableEq F]

theorem fixed_nr : Fixed F fun z : Plan F => z.1.nr z.2 := by
  have x := Fixed.var (F:=F) (X:=Plan F)
  exact (x.fst.snd.snd.fst.fst.inc x.snd.fst.fst).inc x.snd.snd.fst

theorem fixed_old : Fixed F fun z : Plan F × ℕ => z.1.1.toOld z.1.2 z.2 := by
  have x := Fixed.var (F:=F) (X:=Plan F × ℕ)
  have q := x.fst.fst.snd.snd.fst.fst
  have u := x.fst.snd.fst
  have v := x.fst.snd.snd
  have k := q.inc u.fst
  exact Fixed.by_test (x.snd.lt q) x.snd
    (Fixed.by_test (x.snd.lt k) (q.inc (u.snd.get (x.snd.dec q)))
      ((q.inc x.fst.fst.fst.fst).inc (v.snd.get (x.snd.dec k))))

theorem fixed_update : Fixed F fun z : Plan F × ℕ => z.1.1.update z.1.2 z.2 := by
  have x := Fixed.var (F:=F) (X:=Plan F × ℕ)
  have q := x.fst.fst.snd.snd.fst.fst
  have k := q.inc x.fst.snd.fst.fst
  have g := x.fst.fst.snd.snd.snd.snd.fst
  have s := (g.get fixed_old).snd.snd
  have p := x.fst.fst.snd.fst
  exact Fixed.by_test (x.snd.lt q) (g.get x.snd)
    (Fixed.by_test (x.snd.lt k)
      ((p.fst.inc (x.snd.dec q)).pair ((Fixed.bit true).pair s))
      ((p.snd.inc (x.snd.dec k)).pair ((Fixed.bit false).pair s)))

theorem fixed_expand {X : Type} {c i : X → ℕ} {u : X → Ids}
    (h : Fixed F c) (m : Fixed F u) (l : Fixed F i) :
    Fixed F (fun x => expandId (c x) (u x) (i x)) :=
  Fixed.by_test (l.lt h) l (h.inc (m.snd.get (l.dec h)))

theorem fixed_cell : Fixed F fun z : (Plan F × ℕ) × ℕ =>
    z.1.1.1.data (expandId z.1.1.1.c z.1.1.2.1 z.1.2)
      (expandId z.1.1.1.d z.1.1.2.2 z.2) := by
  have x := Fixed.var (F:=F) (X:=(Plan F × ℕ) × ℕ)
  have y := x.fst.fst
  have p := y.fst.snd.fst
  exact (y.fst.snd.snd.snd.fst.get (fixed_expand p.fst y.snd.fst x.fst.snd)).get
    (fixed_expand p.snd y.snd.snd x.snd)

end

/-! Materializing the small panel and restoring all original labels only visit retained variables and compressed cells. -/
section
variable [DecidableEq F] {J : Type*} {T : J → ℝ} {s : ℝ}
open Panel
variable (z : J → Plan F)

omit [DecidableEq F] in
theorem fits_panel (i : J) :
    ((z i).1.nr (z i).2:ℝ) ≤ fee ((z i).1.tiny (z i).2) := by
  have s := size (fun j => (z j).1.tiny (z j).2) i
  exact (Nat.cast_le.mpr (show (z i).1.nr (z i).2 ≤ 2*((z i).1.tiny (z i).2).loom.p by
    change ((z i).1.tiny (z i).2).loom.a ≤ _
    unfold Loom.p; omega)).trans s

theorem paid_panel : Paid F z (fun i => (z i).1.tiny (z i).2)
    (fun i => fee ((z i).1.tiny (z i).2)) := by
  let v := fun i => (z i).1.tiny (z i).2
  have b := baseline v
  have x := Fixed.var (F:=F) (X:=Plan F)
  have m := x.fst.snd.fst
  have r := m.fst.inc x.snd.fst.fst
  have t := m.snd.inc x.snd.snd.fst
  have p := r.payRect t fixed_cell z b (by
    intro i
    obtain ⟨a,g,l⟩ := room v i
    change ((v i).r:ℝ) ≤ _ ∧ ((v i).t:ℝ) ≤ _ ∧ ((v i).r:ℝ)*(v i).t ≤ _
    push_cast at a g l
    dsimp only [Function.comp_apply]
    have i1 := Nat.cast_nonneg (α:=ℝ) (v i).r
    have i2 := Nat.cast_nonneg (α:=ℝ) (v i).t
    exact ⟨by linarith,by linarith,by nlinarith⟩)
  have u := (fixed_nr (F:=F)).payTab
    ((Fixed.num 0).pair ((Fixed.bit false).pair (.num 0))) fixed_update z b (fits_panel z)
  have h := fixed_nr.pair x.fst.snd.snd.fst.snd
  exact (h.paid z b).pair (((r.pair t).paid z b).pair
    (p.pair (u.pair (x.fst.snd.snd.snd.snd.snd.paid z b))))

theorem paid_output (v : J → Reply) :
    Paid F (fun i => (z i,v i)) (fun i => (z i).1.output (z i).2 (v i))
      (fun i => fee ((z i).1.tiny (z i).2)) := by
  let a := fun i => (z i,v i)
  have b := baseline (fun i => (z i).1.tiny (z i).2)
  have x := Fixed.var (F:=F) (X:=Plan F × Reply)
  have j := Fixed.var (F:=F) (X:=((Plan F × Reply) × ℕ) × Mem Bool)
  have k := (j.fst.fst.fst.pair j.fst.snd).seq fixed_old
  have v := j.fst.fst.snd.snd.snd.get j.fst.snd
  have p := (x.fst.seq fixed_nr).payScan (Fixed.bit false).empty
    (v.branch (j.snd.put k (.bit true)) j.snd) a b (fits_panel z)
  exact (x.snd.fst.paid a b).pair ((x.snd.snd.fst.paid a b).pair p)

end

end Heavy

end NR53.Force
