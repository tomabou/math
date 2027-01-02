import NR53.FirstShelf

/-! All initial tapes come from at most two scans of a bit array. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {a : Roster} {i : ℕ}
variable {I : Type*} {X : Type} {T : I → ℝ}

theorem fixed_addPair {a : X → Ids} {i : X → ℕ} (h : Fixed F a) (n : Fixed F i) :
    Fixed F (fun x => addPair (a x) (i x)) := by
  have k := (Fixed.num 2).times n
  exact Tape.fixed_push (Tape.fixed_push h k) (k.inc (.num 1))

theorem paid_inputTape (p : I → ℕ) (b : I → Mem Bool)
    (h : Budget T) (le : ∀ i, (p i : ℝ) ≤ T i) :
    Paid F (fun i => (p i,b i)) (fun i => inputTape (p i) (b i)) T := by
  let a := fun i => (p i,b i)
  have v := Fixed.var (F := F) (X := ((ℕ × Mem Bool) × ℕ) × Ids)
  have t := v.fst.fst.snd.get v.fst.snd
  have c := t.branch (fixed_addPair v.snd v.fst.snd) v.snd
  have u := Fixed.payScan Fixed.left Tape.fixed_nil c a h le
  have w := Fixed.var (F := F) (X := (((ℕ × Mem Bool) × Ids) × ℕ) × Ids)
  have t := (w.fst.fst.fst.snd.get w.fst.snd).neg
  have d := t.branch (fixed_addPair w.snd w.fst.snd) w.snd
  exact (Paid.input.pair u).seq (Fixed.payScan Fixed.left.fst Fixed.right d _ h le)

theorem paid_rootTape (r p : I → ℕ) (b : I → Mem Bool)
    (h : Budget T) (le : ∀ i, (r i : ℝ) ≤ T i) :
    Paid F (fun i => (r i,p i,b i)) (fun i => rootTape (r i) (p i) (b i)) T := by
  have v := Fixed.var (F := F) (X := ((ℕ × ℕ × Mem Bool) × ℕ) × Ids)
  have t := v.fst.fst.snd.snd.get v.fst.snd
  have k := ((Fixed.num 2).times v.fst.fst.snd.fst).inc v.fst.snd
  exact Fixed.payScan Fixed.left Tape.fixed_nil (t.branch (Tape.fixed_push v.snd k) v.snd)
    _ h le

theorem fixed_emptyShelf : Fixed F (fun _ : X => emptyShelf) :=
  Tape.fixed_nil.empty.pair (((Fixed.num 0).pair (.num 0)).empty.pair
    ((Fixed.num 0).pair Tape.fixed_nil).empty)

theorem paid_rootShelf (p : I → Ids) (h : Budget T) (le : ∀ i, ((p i).1:ℝ) ≤ T i) :
    Paid F p (fun i => rootShelf (p i)) T := by
  have v := Fixed.var (X := Ids) (F := F)
  have a := v.pair (fixed_emptyShelf.pair (v.pair (.num 0)))
  apply (a.paid p h).seq
  exact paid_saveAll p (fun _ => emptyShelf) p (fun _ => 0)
    (fun _ i => (i,Tape.nil)) h (U := fun _ => 1) (fun _ => le_rfl)
    (by simpa using le) ((Fixed.right.pair Tape.fixed_nil).paid _ (fun _ => le_rfl))

end NR53.Ordinary.HI
