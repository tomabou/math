import NR53.ArchiveIndex

/-! Appending a scalar record has fixed cost. A comparison against a sorted column and a sentry gives a logarithmic query. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}

variable [DecidableEq F]

theorem fixed_nil {z : X → Y} (h : Fixed F z) : Fixed F (fun x => nil (z x)) :=
  (Fixed.num 0).pair h.empty

theorem fixed_snoc {q : X → File Y} {v : X → Y} (h : Fixed F q) (a : Fixed F v) :
    Fixed F (fun x => snoc (q x) (v x)) :=
  (h.fst.inc (.num 1)).pair (h.snd.put h.fst a)

theorem pay_cut {m : X → ℕ} {p : X → ℕ → Bool}
    (q : I → X) (v : Fixed F m) (w : Fixed F (fun x : X × ℕ => p x.1 x.2)) :
    Paid F q (fun i => cut (m (q i)) (p (q i))) (fun i => (logFactor (m (q i)):ℝ)) := by
  have a := Fixed.var (F:=F) (X:=X × ℕ)
  have b : Fixed F (fun x : X × ℕ => decide (m x.1 ≤ x.2)) :=
    (a.snd.lt (a.fst.seq v)).neg.congr (fun x => by apply Bool.eq_iff_iff.mpr; simp)
  have t := (b.either w).paid (fun i : I × ℕ => (q i.1,i.2))
    (T:=fun _ => 1) (fun _ => le_rfl)
  have z := Bisect.paid (a:=q) (T:=fun _ => 1)
    (f:=fun i => stopAt (m (q i)) (p (q i))) (fun _ => le_rfl) v t
  simpa only [mul_one,cut] using z

end NR53.Front.Archive
