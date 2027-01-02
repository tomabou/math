import NR15.Root.VaultSampling

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F : Type} [Field F] [DecidableEq F] {J : Type} {X : Type}
    {ε : ℝ} {x : J → X} {T : J → ℝ} {D : J → Factors F} {s t : J → Stack}
    {m n q : J → ℕ} {z : J → Product F}

theorem pay_build (u : 0 < ε) (h : ∀ i, 0 < (s i).1) (v : ∀ i, (s i).1 ≤ n i)
    (cap : ∀ i, forming ε (s i).1 (width (D i)) (n i) ≤ T i)
    (a : Paid F x D T) (b : Paid F x s T) (c : Paid F x n T) :
    Paid F x (fun i => build (D i) (s i) (n i)) T := by
  have cap₁ i := (form_box (h i)).1.trans (cap i)
  have cap₂ i := (form_box (h i)).2.trans (cap i)
  have f (i) := covers u (h i) (v i) (cap₁ i)
  have y : Budget T := fun i => (f i).1
  have sq : Bands.Box (fun i => (s i).1) (fun i => (s i).1) T :=
    fun i => ⟨(f i).2.1,(f i).2.1,(mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (v i)) (by positivity)).trans (f i).2.2.2.2.1⟩
  have box : Bands.Box (fun i => (s i).1) n T :=
    fun i => ⟨(f i).2.1,(f i).2.2.2.1,(f i).2.2.2.2.1⟩
  have rows := pay_scan u h v cap₁ a b c
  let V := Stack × Grid F
  have l := Fixed.var (F:=F) (X:=V)
  have t := Fixed.var (F:=F) (X:=(V × ℕ) × ℕ)
  have z := t.fst.fst
  have g : Paid F x (fun i => scanIds (D i) (s i) (n i)) T :=
    (b.pair rows).seq (l.fst.fst.payRect l.fst.fst
      ((z.snd.get t.fst.snd).get (z.fst.snd.get t.snd)) _ y sq)
  have head := square_product F ε u
  have inv : Paid F x (fun i => invert (D i) (s i) (n i)) T :=
    (b.fst.pair g).seq ((Elim.paid_invert head (by linarith) _ _ h).mono
      (fun i => (pow_le_wide (h i) (v i) _).trans (cap₂ i)))
  let C (i : J) := rectangle (s i).1 (s i).1 fun p q => -(invert (D i) (s i) (n i)).2 q p
  have j : Paid F x C T := (b.pair inv.snd).seq
    (l.fst.fst.payRect l.fst.fst (show Fixed F (fun p : (V × ℕ) × ℕ => -p.1.1.2 p.2 p.1.2) by circuit) _ y sq)
  let A (i : J) : NR53.Job F := (((s i).1,(s i).1),C i,scanRows (D i) (s i) (n i))
  have arg : Paid F x (fun i => (A i,n i)) T :=
    ((b.fst.pair b.fst).pair (j.pair rows)).pair c
  have prod := arg.seq ((head.wide (by linarith) A n h v
    (fun _ => le_rfl) (fun _ => le_rfl)).mono cap₂)
  exact inv.snd.pair ((Bands.pay_turn y box b.fst c prod).pair rows)

end NR15.Root.Vault
