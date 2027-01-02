import NR15.Flag.CapeBacks
/-! Creating the two numerical relocation maps and path lengths
requires only the two arrays of directory entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {I : Type*} {T : I → ℝ} {w z : I → Book F} {l : I → Log}
    {r : I → ℕ} (p₀ : Budget T) (p₁ : ∀ i, 1 ≤ r i)
    (cap : ∀ i, (r i:ℝ)*r i ≤ T i)
    (a : ∀ i, (w i).2.1 ≤ r i) (b : ∀ i, (z i).2.1 ≤ r i)
abbrev Plan (F : Type) := Book F × Book F × Log

include p₀ p₁ cap
omit p₀ in
theorem room {s : I → ℕ} (h : ∀ i, s i ≤ r i) (i) : (s i:ℝ) ≤ T i :=
  (Nat.cast_le.mpr (h i)).trans ((le_mul_of_one_le_right
    (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (p₁ i))).trans (cap i))

omit p₀ p₁ in
theorem slots_room {s : I → ℕ} (h : ∀ i, s i ≤ r i) (i) :
    (s i:ℝ)*r i ≤ (1:ℕ)*T i := by
  rw [Nat.cast_one,one_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (Nat.cast_nonneg _)).trans (cap i)

include a
theorem pay_count {L D : I → Mem ℕ} :
    Paid F (fun i => (w i,L i,D i)) (fun i => sideCount (w i) (L i) (D i)) T := by
  let s i := (w i).2.1
  let y i := (w i,L i,D i)
  let f i q n := below (w i) (L i) q n && decide (D i n ≠ 0)
  have c : Budget (fun i => (r i:ℝ)) := fun i => Nat.one_le_cast.mpr (p₁ i)
  apply Paid.tabulate (n:=s) (base:=fun _ => 0)
    (f:=fun i q => (NR53.enumerate (f i q) (s i)).1)
    p₀ c 1 (slots_room cap a) (Fixed.var.fst.snd.fst.paid _ p₀) ((Fixed.num 0).paid _ p₀)
  have e : Fixed F (fun x : ((Book F × Mem ℕ × Mem ℕ) × ℕ) × ℕ =>
      below x.1.1.1 x.1.1.2.1 x.1.2 x.2 && decide (x.1.1.2.2 x.2 ≠ 0)) := by circuit
  exact (Fixed.enumerate Fixed.var.fst.fst.snd.fst e
    (fun j : Tick s => (y j.1,j.2.val)) (c.pull Sigma.fst)
    (fun j => Nat.cast_le.mpr (a j.1))).fst

include b
theorem pay_links :
    Paid F (fun i => (w i,z i,l i)) (fun i => links (w i) (z i) (l i)) T := by
  have v := Fixed.var (F:=F) (X:=Plan F)
  have e : Fixed F (fun d : (Plan F × ℕ) × Grid ℕ => place d.1.1.2.1.2 d.1.2 d.2) := by
    circuit
  have q := v.snd.fst.snd.fst.payScan ((Fixed.num 0).empty.empty) e
    (fun i => (w i,z i,l i)) p₀ (room p₁ cap b)
  have j : Fixed F (fun d : (Plan F × Grid ℕ) × ℕ =>
    linkAt d.1.1.1 d.1.1.2.1 d.1.2 d.1.1.2.2 d.2) := by circuit
  exact (Paid.input.pair q).seq (Fixed.payTab Fixed.var.fst.fst.snd.fst
    (Fixed.num 0) j _ p₀ (room p₁ cap a))

theorem pay_archive :
    Paid F (fun i => (w i,z i,l i)) (fun i => archive (w i) (z i) (l i)) T := by
  let s i := (z i).2.1
  let y i := ((w i,z i,l i),links (w i) (z i) (l i))
  have c : Budget (fun i => (r i:ℝ)) := fun i => Nat.one_le_cast.mpr (p₁ i)
  apply (Paid.input.pair (pay_links p₀ p₁ cap a b)).seq
  apply Paid.tabulate (a:=y) (n:=s) (base:=fun _ => 0)
    (f:=fun i => backwards (y i).2 (w i).2.1)
    p₀ c 1 (slots_room cap b) (Fixed.var.fst.snd.fst.snd.fst.paid _ p₀) ((Fixed.num 0).paid _ p₀)
  have e : Fixed F (fun x : (((Plan F × Mem ℕ) × ℕ) × ℕ) =>
    decide (x.1.1.2 x.2 = x.1.2+1)) := by circuit
  exact (Fixed.enumerate Fixed.var.fst.fst.fst.snd.fst e
    (fun j : Tick s => (y j.1,j.2.val)) (c.pull Sigma.fst)
    (fun j => Nat.cast_le.mpr (a j.1))).thenFixed
      (show Fixed F NR15.Tier.Fold.number by unfold NR15.Tier.Fold.number;circuit)
      (c.pull Sigma.fst)

end NR15.Flag.Aux.Ridge

