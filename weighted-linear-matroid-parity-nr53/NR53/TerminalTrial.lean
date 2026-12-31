import NR53.TerminalArchive
import NR53.TerminalBasis
import NR53.RollBasis

/-! Roll out a terminal file after removing the previous private axes. Use one scalar address conversion at every original terminal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Terminal
section
open Matrix Finset Skew Phys Phase
open Phys.Roll hiding Addr Format
variable {F : Type} [Field F] {n : ℕ}
variable {V : Type} {r p : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    {f : Roll.File F} {Z : Table F p f.1 V} {loc : V → Roll.Addr}

/-! Construct the inverse of the pair permutation by a scan and translate every leg by the two scalar address arrays. -/
def translate (p : ℕ) (m : Mem ℕ) (v : Branched.Addr) :=
  let u := Ordinary.invIds (p,m)
  tab 0 (2*p) fun i => name v (u (i/2)) (decide (i%2=1))

theorem invert {m : Mem ℕ} {a : Fin p × Bool ≃ Fin n} (o : Order J r m a) (i : Fin p) :
    Ordinary.invIds (p,m) (m i.val) = i.val := by
  obtain ⟨l,w⟩ := Refine.last_mem m i.isLt
  let j : Fin p := ⟨_,l⟩
  have e : a (j,false) = a (i,false) := by
    apply Fin.ext
    rw [← o.ids,← o.ids,show m j.val = m i.val from w]
  exact congrArg Fin.val (Prod.mk.inj (a.injective e)).1

theorem back {m : Mem ℕ} {a : Fin p × Bool ≃ Fin n} (o : Order J r m a)
    (v : Branched.Addr) (i : Fin p) (b : Bool) :
    translate p m v (a (i,b)).val = name v i.val b := by
  have k := Fintype.card_congr a
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at k
  have l : (a (i,b)).val < 2*p := (a (i,b)).isLt.trans_eq (by omega)
  have y : decide (leg b=1) = b := by cases b <;> rfl
  obtain ⟨u,w⟩ := at_leg (m i.val) b
  rw [translate,tab_in _ _ l,← o.ids,u,w,y,invert o]

/-! Access the correct row, price, membership and matrix data through the converted terminal addresses. -/
section
variable {m : Mem ℕ × Mem ℕ} {a : Fin p × Bool ≃ Fin n} {g : ↥J × Bool ≃ Fin r}
namespace Reads
variable (b : Lines g a)

include b

variable (q : Order J r m.1 a)

end Reads
end

/-! Materialize an exact sheet on the preceding unextended input. The old private coordinates do not occur in the new output. -/

end

/-! The completed dictionary is an exact certificate on the unextended digit, for the mask produced by that same execution. -/
section
open Matrix Finset Skew Phys Front Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p}
  {J K : Selection p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {v : Addr} {x : Tableau F} {z : Depot F} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F}
open Rounds
variable {k : ℕ} {δ : ℝ} {d : Reader F} {t : Trial F}

/-! Scalar relabelling and archive construction on a terminal dictionary of arbitrary depth. -/
section
variable {I : Type*} {T : I → ℝ}
open Ordinary Reprice

theorem labels_cost (b : I → Roll.Source F)
    (a : ∀ i, CompletePairs (b i).1.matrix ((b i).1.decode (b i).2))
    (g : Budget T) (r : ∀ i, ((b i).1.rows:ℝ) ≤ T i) (l : ∀ i, ((b i).1.pairs:ℝ) ≤ T i) :
    Paid F b (fun i => Roll.labels (b i).1 (b i).2) T := by
  let y := fun i => current (b i).1 (b i).2
  have f := (Roll.feed_cost.seq current_cost).paid b g
  have m := f.seq (paid_roster y g r l)
  have n := f.seq (paid_back y (fun i => current_valid (a i)) g r l)
  have w := Fixed.var (F := F) (X := Roll.ListInput F)
  have u := Fixed.var (F := F) (X := Roll.ListInput F × ℕ)
  have o := u.fst.snd.fst
  have v := u.fst.snd.snd
  have z := (u.fst.fst.snd.get u.snd).branch (v.fst.get u.snd)
    ((o.fst.fst.inc o.snd.fst.fst).inc (v.snd.snd.get u.snd))
  let x := fun i => (b i,roster (y i),backIds (roster (y i)))
  exact (Paid.input.pair (m.pair n)).seq
    (w.fst.fst.fst.snd.payTab (.num 0) z x g l)

theorem translate_cost (p : I → ℕ) (m : I → Mem ℕ) (v : I → Branched.Addr)
    (g : Budget T) (l : ∀ i, (p i:ℝ) ≤ T i) (l' : ∀ i, ((2*p i:ℕ):ℝ) ≤ T i) :
    Paid F (fun i => ((p i,m i),v i)) (fun i => translate (p i) (m i) (v i)) T := by
  let b := fun i => (p i,m i)
  have t := paid_inv (F:=F) b g l
  let y := fun i => (p i,invIds (b i),v i)
  have w := Fixed.var (F:=F) (X:=ℕ × Mem ℕ × Branched.Addr)
  have u := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ × Branched.Addr) × ℕ)
  have j := u.fst.snd.fst.get (u.snd.quot (.num 2))
  have f := u.fst.snd.snd.fst.get j
  have z := ((u.snd.rem (.num 2)).eq (.num 1)).branch (u.fst.snd.snd.snd.fst.get f) f
  exact (Paid.input.fst.fst.pair ((Paid.input.fst.seq t).pair Paid.input.snd)).seq
    (((Fixed.num 2).times w.fst).payTab (.num 0) z y g l')

end

end

end NR53.Branched.Terminal
