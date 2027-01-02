import NR15.Root.VaultPrice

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

theorem pay_sample (u : 0 < ε) (h : ∀ i, 0 < (s i).1) (v : ∀ i, (s i).1 ≤ (t i).1)
    (cap : ∀ i, sampling ε (s i).1 (width (D i)) (t i).1 ≤ T i)
    (a : Paid F x D T) (b : Paid F x s T) (c : Paid F x t T) :
    Paid F x (fun i => sample (D i) (s i) (t i)) T := by
  have f (i) := covers u (h i) (v i) (cap i)
  have y : Budget T := fun i => (f i).1
  have l := Query.pay_left y
    (fun i => ⟨(f i).2.1,(f i).2.2.1,(f i).2.2.2.2.2.2⟩) b.fst a.fst.fst a.snd.fst b.snd
  have r := Query.pay_right y
    (fun i => ⟨(f i).2.2.1,(f i).2.2.2.1,(f i).2.2.2.2.2.1⟩) a.fst.fst c.fst a.snd.snd c.snd
  let j : J → NR53.Job F := fun i => (((s i).1,width (D i)),
    Chart.rightSide (s i).1 (width (D i)) (Port.left (D i)) (s i).2,
    FactorCode.gather (width (D i)) (t i).1 (Port.right (D i)) (t i).2)
  have w : Paid F x (fun i => (j i,(t i).1)) T :=
    ((b.fst.pair a.fst.fst).pair (l.pair r)).pair c.fst
  have z := w.seq (((thin_product F ε u).narrow (by linarith) j (fun i => (t i).1) h v).mono
    (fun i => (sampling_eq (h i)).symm.le.trans (cap i)))
  let V := (ℕ × ℕ) × Grid F × (Mem ℕ × Mem ℕ) × Grid F
  have H := Fixed.var (F := F) (X := V)
  have p := Fixed.var (F := F) (X := (V × ℕ) × ℕ)
  have B := p.fst.fst.snd
  have i := B.snd.fst.fst.get p.fst.snd
  have k := B.snd.fst.snd.get p.snd
  have d := ((B.fst.get i).get k).sub ((B.snd.snd.get p.fst.snd).get p.snd)
  exact ((b.fst.pair c.fst).pair (a.fst.snd.pair ((b.snd.pair c.snd).pair z))).seq
    (H.fst.fst.payRect H.fst.snd d _ y
      (fun i => ⟨(f i).2.1,(f i).2.2.2.1,(f i).2.2.2.2.1⟩))

theorem pay_scan (u : 0 < ε) (h : ∀ i, 0 < (s i).1) (v : ∀ i, (s i).1 ≤ n i)
    (cap : ∀ i, sampling ε (s i).1 (width (D i)) (n i) ≤ T i)
    (a : Paid F x D T) (b : Paid F x s T) (c : Paid F x n T) :
    Paid F x (fun i => scanRows (D i) (s i) (n i)) T := by
  have f (i) := covers u (h i) (v i) (cap i)
  have y : Budget T := fun i => (f i).1
  have H := Fixed.var (F:=F) (X:=ℕ)
  have w : Paid F x (fun i => tab 0 (n i) id) T :=
    c.seq (H.payTab (.num 0) Fixed.right _ y (fun i => (f i).2.2.2.1))
  exact pay_sample (t:=fun i => (n i,tab 0 (n i) id)) u h v cap a b (c.pair w)

end NR15.Root.Vault
