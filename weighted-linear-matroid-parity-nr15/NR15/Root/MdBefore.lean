import NR15.Root.MdIdle
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR15.Root.Tilt
open NR15.Root.Pivot
open NR53 NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Wedge.Recover

open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n h s t m j d D i l k : ℕ} {T : ι → ℝ}
  {x : Wave F} {M : Mem (Pile F)} {Z : List (Fin x.width)}
  {sides₀ : Fin x.width → Bool} {root ρ : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π τ : Fin x.width → ℤ}
  {Q : FamilyOut F (Fin x.width)} {Δ : Set (Fin x.width)} {W : List (Fin x.width)}
  {A : Form F (Fin x.width → F)}
  {A₀ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {y : Ext F (Fin x.width → F)} {w b : ℤ}
variable {N H S L P : ι → ℕ} {X : ι → Wave F} {B : ι → Mem (Pile F)} {G : ι → NR53.Job F}

open NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR53.Branched NR15.Flag.Panel


open NR15.Root.Mid NR15.Root.Slice NR15.Root.Tidy NR15.Root.Needles
variable {a N₁ H₁ M₁ Q₁ : ℕ} {f : Postorder.Split.Table} {p : Mem ℕ}
  {V U W₀ : Grid F} {g : Mem Bool}
  {F₁ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ} {Q₀ Q₁₀ M₀ a₀ : ι → ℕ}
  {V₁ U₁ W₁ : ι → Grid F} {Y : ∀ i, List (Fin (X i).width)}

open NR53.Repair.Actual.Middle.Veil.Release
open NR15.Root.Weave NR15.Cedar NR15.Root.Labels
variable {q b : ℕ} {z : Shelf F}


open NR53.Branched.Rounds

def extra (δ : ℝ) (N H : ℕ) : ℝ := 3824*pageRate δ (H*H) N

def allowance (δ : ℝ) (N H M : ℕ) : ℝ :=
  if 2*(M*M) ≤ H then 0 else extra δ N H

/-- Above the square-root threshold use the unrestricted sparse pass.
It returns exactly the same packet, cuts and column locations. -/
structure Unrestricted (x : Wave F) (N H D : ℕ) : Prop where
  room : 2*(x.width + H*H) ≤ N
  scale : 28*x.height+5 ≤ H*H
  limit : 14 ≤ H
  count : x.old.1 ≤ N
  logs : logFactor D ≤ 8*logFactor N

theorem Unrestricted.cap (c : Unrestricted x N₁ H₁ D) :
    ArchiveSpace (H₁*H₁) N₁ x.width (2*x.height) x.old.1 D := by
  have h := c.limit
  have v : 196 ≤ H₁*H₁ := Nat.mul_le_mul h h
  have y := c.room
  have r := c.scale
  refine ⟨by omega,by omega,by omega,by omega,?_,c.logs⟩
  exact c.count.trans ((show N₁ ≤ 165*N₁ by omega).trans
    (Nat.le_mul_of_pos_right _ (logFactor_pos _)))

theorem Unrestricted.fee (e : 0 < δ) (v : Wave.Eligible x M D Z)
    (c : Unrestricted x N₁ H₁ D) :
    archiveBill δ x.operand Z.length D ≤ extra δ N₁ H₁ :=
  (v.archive le_rfl c.cap e).trans (mul_le_mul_of_nonneg_left
    (trimmed_plain ..) (by norm_num))

theorem unabridged (e : 0 < δ)
    (c : ∀ i, Unrestricted (X i) (N i) (H i) (P i))
    (v : ∀ i, Wave.Eligible (X i) (B i) (P i) (Y i)) :
    Paid F (fun i => (thin (X i).operand,B i)) (fun i => shortOutput (X i).operand)
      (fun i => extra δ (N i) (H i)) := by
  let z := fun i => (X i).operand
  have u := survey_paid_from_piles e z Y (fun i => (v i).valid) B P
    (fun i => (v i).uses) (fun i => (v i).bounded)
  have s := survey_guide_from_piles e z Y (fun i => (v i).valid) B P
    (fun i => (v i).uses) (fun i => (v i).bounded)
  exact (u.fst.pair (u.snd.pair s)).mono (fun i => (c i).fee e (v i))

def choice (δ : ℝ) (N H M S : ℕ) := max (Press.bill δ H S N) (allowance δ N H M)
structure Prepared (x : Wave F) (M : Mem (Pile F)) (D : ℕ) (Z : List (Fin x.width))
    (n h m s l : ℕ) : Prop where
  scope : Unrestricted x n h D
  eligible : Wave.Eligible x M D Z
  room : h ≤ s
  shallow : 2*(m*m) ≤ h → Conditions x M D Z n h s l

theorem Prepared.given (p : Prepared x M D Z N₁ H₁ M₁ s l)
    (e : 0 < δ) : Press.Room δ H₁ s N₁ := by
  have t := p.scope.room
  have r := p.scope.scale
  exact ⟨by have := p.scope.limit;omega,p.room,by omega,e⟩

theorem choice_paid (e : 0 < δ)
    (p : ∀ i, Prepared (X i) (B i) (P i) (Y i) (N i) (H i) (M₀ i) (S i) (L i)) :
    Paid F (fun i => ((thin (X i).operand,B i),H i,M₀ i))
      (fun i => shortOutput (X i).operand) (fun i => choice δ (N i) (H i) (M₀ i) (S i)) := by
  let a := fun i => ((thin (X i).operand,B i),H i,M₀ i)
  let r := fun i => choice δ (N i) (H i) (M₀ i) (S i)
  have q : Budget r := fun i => le_max_of_le_left ((p i).given e).one
  have f : Fixed F (fun z : ℕ×ℕ => decide (2*(z.2*z.2) ≤ z.1)) := by circuit
  let b := fun i => decide (2*(M₀ i*M₀ i) ≤ H i)
  have d := Paid.input (F:=F) (a:=a) (T:=r)
  apply Paid.split (p:=b) q (d.snd.thenFixed f q)
  · let I := {i // b i = true}
    have m := fun i : I => (p i.val).shallow (of_decide_eq_true i.property)
    have g := fun i : I => (m i).eligible
    have u := Canvas.fast_paid e (fun i : I => S i.val) (fun i : I => (X i.val).operand)
      (fun i : I => Y i.val) (fun i => (g i).valid)
      (fun i : I => B i.val) (fun i : I => L i.val)
      (fun i => (g i).uses) (fun i => (g i).bounded) (fun i => (m i).given)
      (fun i => (m i).lists)
    exact Paid.input.fst.seq (u.mono fun _ => le_max_left _ _)
  let J := {i // b i ≠ true}
  have u := unabridged e (fun i : J => (p i.val).scope) (fun i => (p i.val).eligible)
  refine Paid.input.fst.seq (u.mono fun i => le_max_of_le_right ?_)
  have g : ¬ 2*(M₀ i.val*M₀ i.val) ≤ H i.val := fun t => i.property (decide_eq_true t)
  exact le_of_eq (if_neg g).symm


end NR15.Root.Tilt
