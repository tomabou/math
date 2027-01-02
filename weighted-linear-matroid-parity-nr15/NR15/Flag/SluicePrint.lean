import NR15.Flag.SluicePay
/-! Copy from local rectangular positions to arbitrary names in
both coordinates. The input is indexed target first, the output
is indexed probe first. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Sluice
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {x : Job F} {y : Ids} {d : Mem (Event F)}

abbrev Copy (F : Type) := (Ids × Ids) × Grid F × Grid F
def copy (a : Copy F) :=
  Tile.paste a.1.2 a.1.1 (fun j i => a.2.1 (num a.1.1 i-1) (num a.1.2 j-1)) a.2.2
variable {z : Copy F}

theorem copy_on (i₀ : Set.InjOn z.1.1.2 (range z.1.1.1))
    (j₀ : Set.InjOn z.1.2.2 (range z.1.2.1)) (p : i < z.1.1.1) (q : j < z.1.2.1) :
    copy z (z.1.2.2 j) (z.1.1.2 i) = z.2.1 i j := by
  rw [copy,Tile.value,ite_eq_left (And.intro (named q) (named p)),numbered i₀ p,numbered j₀ q]
  rfl

theorem copy_off (e : ¬(j ∈ Tile.names z.1.2 ∧ i ∈ Tile.names z.1.1)) :
    copy z j i = z.2.2 j i := by rw [copy,Tile.value,ite_eq_right e]

abbrev Plan (F : Type) := Copy F × Mem ℕ × Mem ℕ
def chosen (z : Plan F) (j i : ℕ) := z.1.2.1 (z.2.1 i-1) (z.2.2 j-1)

theorem paid_copy {Y : ι → Copy F} (b : Budget T)
    (s : ∀ i, ((Y i).1.1.1:ℝ) ≤ T i)
    (q : ∀ i, ((Y i).1.2.1:ℝ) ≤ T i)
    (w : ∀ i, ((Y i).1.1.1:ℝ)*(Y i).1.2.1 ≤ T i) :
    Paid F Y (copy ∘ Y) T := by
  let W := Paid.input (F:=F) (a:=Y) (T:=T)
  let V := Fixed.var (F:=F) (X:=Plan F)
  have e := W.pair ((W.fst.fst.seq (paid_num b s)).pair (W.fst.snd.seq (paid_num b q)))
  refine e.seq (Tile.paid V.fst.fst.snd V.fst.fst.fst
    (show Fixed F (fun x : (Plan F × ℕ) × ℕ => chosen x.1.1 x.1.2 x.2) by circuit)
    V.fst.snd.snd b ?_)
  intro i
  change (((Y i).1.2.1 * (Y i).1.1.1 : ℕ):ℝ) ≤ _
  rw [Nat.mul_comm,Nat.cast_mul]
  exact w i

end NR15.Flag.Aux.Sluice

