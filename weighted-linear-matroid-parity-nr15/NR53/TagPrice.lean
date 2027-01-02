import NR53.BandTips
import NR53.PaidSplit
import NR53.BandOutput

/-! Charge scalar scans for successor offsets and for membership in
the surviving supports. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder.Bands
variable {F : Type} [Field F] [DecidableEq F] {K : Type*} {U : K → ℝ}

theorem fixed_bands : Fixed F bands :=
  (((Fixed.num 2).times Fixed.var).inc (.num 1)).inc (.num 1)

theorem fixed_size : Fixed F batchSize := by
  have x := Fixed.var (F := F) (X := Indexing)
  exact (x.snd.fst.fst.times (x.fst.seq fixed_bands)).times (.num 2)

theorem fixed_tag : Fixed F (fun x : Indexing × ℕ => atTag x.1 x.2) := by
  have x := Fixed.var (F := F) (X := Indexing × ℕ)
  have a := x.fst.fst
  have w := a.seq fixed_bands
  have h := x.snd.quot (.num 2)
  have p := x.fst.snd.fst.snd.get (h.quot w)
  have j := h.rem w
  have u := x.snd.rem (.num 2)
  have l := (((Fixed.num 2).times a).inc (.num 1)).dec j
  have t := j.atMost a
  have k := Fixed.by_test t j (l.inc (.num 1))
  have v := Fixed.by_test (u.eq (.num 0)) (p.get k).fst (p.get k).snd
  have c := x.fst.snd.snd
  exact Fixed.by_test t ((c.fst.get j).get v) ((c.snd.get l).get v)

theorem paid_stale (x : K → Indexing) (h : Budget U) (le : ∀ i,
    (batchSize (x i):ℝ)*((batchSize (x i):ℝ)+1) ≤ U i) :
    Paid F x (fun i => stale (x i)) U := by
  have a := Fixed.var (F := F) (X := (Indexing × ℕ) × ℕ)
  have u := a.fst.seq fixed_tag
  have v := (a.fst.fst.pair a.snd).seq fixed_tag
  exact Fixed.flags fixed_size fixed_size
    ((v.fst.both (u.snd.fst.eq v.snd.fst)).both
      ((u.snd.snd.fst.inc (.num 1)).eq v.snd.snd.fst)) x h le

theorem paid_marked (x : K → Indexing) (n : K → ℕ) (h : Budget U) (le : ∀ i,
    (batchSize (x i):ℝ)*((batchSize (x i):ℝ)+1) ≤ U i)
    (len : ∀ i, (n i:ℝ)*((batchSize (x i):ℝ)+1) ≤ U i) :
    Paid F (fun i => (x i,n i)) (fun i => marked (x i) (n i)) U := by
  have a := Fixed.var (F := F) (X := (((Indexing × ℕ) × Mem Bool) × ℕ) × ℕ)
  have u := (a.fst.fst.fst.fst.pair a.snd).seq fixed_tag
  have d := a.fst.fst.snd.get a.snd
  have b := Fixed.var (F := F) (X := (Indexing × ℕ) × Mem Bool)
  have inp := Paid.input (F := F) (a := fun i => (x i,n i)) (T := U)
  exact (inp.pair (inp.fst.seq (paid_stale x h le))).seq
    (Fixed.flags b.fst.snd (b.fst.fst.seq fixed_size)
      ((u.fst.both d.neg).both (u.snd.snd.snd.get a.fst.snd))
      (fun i => ((x i,n i),stale (x i))) h len)

/-! A complete scalar cost derivation for applying the archive to
both input masks. -/
section
open Ordinary

abbrev Back := ((ℕ × ℕ) × Answer × Mem ℕ) × Indexing

def unpack (w : Back) :=
  readback w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 w.2

theorem paid_unpack (w : K → Back) (h : Budget U)
    (st : ∀ i, (batchSize (w i).2:ℝ)*((batchSize (w i).2:ℝ)+1) ≤ U i)
    (pr : ∀ i, ((w i).1.1.2:ℝ)*((batchSize (w i).2:ℝ)+1) ≤ U i)
    (un : ∀ i, ((w i).1.1.1:ℝ)*(((w i).2.2.1.1:ℝ)+1) ≤ U i) :
    Paid F w (fun i => unpack (w i)) U := by
  have raw := Paid.input (F := F) (T := U) (a := w)
  have hit := (raw.snd.pair raw.fst.fst.snd).seq
    (paid_marked (fun i => (w i).2) (fun i => (w i).1.1.2) h st pr)
  have x := Fixed.var (F := F) (X := Back)
  have u := Fixed.var (F := F) (X := (Back × ℕ) × ℕ)
  have m := u.fst.fst.fst.snd.snd.get u.fst.snd
  have k := (u.fst.fst.snd.snd.fst.snd.get u.snd).get (.num 0)
  have goneCost := Fixed.flags x.fst.fst.fst x.snd.snd.fst.fst
    ((m.eq k.fst).either (m.eq k.snd)) w h un
  have t := Fixed.var (F := F) (X := Back × Mem Bool)
  have j := Fixed.var (F := F) (X := (Back × Mem Bool) × ℕ)
  have a := j.fst.fst.fst.snd.fst
  have b := j.fst.snd.get j.snd
  refine (raw.snd.snd.fst.fst).pair (Paid.pair ?_ ?_)
  · refine (raw.pair hit).seq (Fixed.payTab t.fst.fst.fst.snd (.bit false)
      ((a.fst.get j.snd).xor b)
      (fun i => (w i,marked (w i).2 (w i).1.1.2)) h ?_)
    intro i
    exact le_trans (le_mul_of_one_le_right (by positivity)
      (by simp : 1 ≤ (batchSize (w i).2:ℝ)+1)) (pr i)
  · refine (raw.pair goneCost).seq (Fixed.payTab t.fst.fst.fst.fst (.bit false)
      ((a.snd.get j.snd).both b.neg)
      (fun i => (w i,gone (w i).1.1.1 (w i).1.2.2 (w i).2.2.1)) h ?_)
    intro i
    exact le_trans (le_mul_of_one_le_right (by positivity)
      (by simp : 1 ≤ ((w i).2.2.1.1:ℝ)+1)) (un i)

end

end NR53.Ladder.Bands
