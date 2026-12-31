import NR53.HoopoeSupported
import NR53.BookProgram
import NR53.WideLabVisitBook

/-! A certified crown also handles an empty ordinary answer, without an artificial nonempty hypothesis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Force
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {F U H : Type} [Field F] [DecidableEq F] {a : Argument F}
  {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ} {T : Finset U}
  {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {Z : Finset (Fin (size a))} {B : H → Set (Fin (count a))}
  {A : Form F (Fin (size a) → F)} {cost : Fin (count a) → ℤ}
  {m N d : ℕ} {w : H → ℕ} {δ β : ℝ}
open scoped Classical
open NR53.Branched.Rescan.Period
variable {p₀ : Solver F}

theorem Crown.support (v : Crown a R S π σ Z T A Q cost B)
    (g : Capacity a R T m N d w) (b : 0 ≤ β) (q : Children δ p₀ β N d a R S π σ Q w) :
    Supported δ p₀ β m N d a (Groups.Result Q S Z π σ A cost) := by
  refine ⟨b,g.axes,?_,?_⟩
  · intro e
    have l : Z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i t
      have p : (sheet a).used i.val = true := (v.table.used i).mpr ⟨.inl ⟨i,t⟩,rfl⟩
      have r : flagged (size a) (sheet a).used = true := by
        rw [flagged_iff]
        exact ⟨_,i.isLt,p⟩
      simp [enter,r] at e
    rw [l]
    exact empty_result
  intro e
  rw [enter,v.first,Bool.not_true,Bool.false_or,flagged_iff] at e
  obtain ⟨i,t,f⟩ := e
  obtain ⟨j,_⟩ := (v.table.used ⟨i,t⟩).mp f
  let _ : Nonempty (Main Z ↥T) := ⟨j⟩
  exact ⟨v.entry g,v.certified g b q,rfl,rfl,rfl,rfl,rfl,fun _ t => t⟩

/-! Include the physical flag scan even when no direction is selected at the top. -/
section
variable {C : Return F → Prop} {p : Solver F} {l : ℕ}
  {I : Type*} {X : I → Argument F} {m₁ N₁ d₁ : I → ℕ} {β₁ : I → ℝ}
  {Y : I → Return F → Prop} {V : I → ℝ}

theorem top_margin (e : 0 < δ) (q : 0 ≤ β) (m N d ℓ k : ℕ) :
    (N:ℝ)+1 ≤ crownTime δ β m N d ℓ k := by
  have h : (2:ℝ) < 9/4+δ := by linarith
  have j := Upper.unitFee_nn h
  have u := Upper.rate_nn h q N (d+1)
  have f := excess_nn (9/4+δ-1) k
  have t := excess_nn (9/4+δ-1) ℓ
  unfold crownTime Upper.allowance Upper.stake
  exact le_add_of_nonneg_right (by positivity)

theorem Supported.active (g : Supported δ p₀ β m N d a C) (q : CertifiedPage.Solves δ p₀ p l)
    (u : enter a = true) : ((p.run a).2:ℝ) ≤ l * outputTime δ β m N d a (p.run a).1 := by
  obtain ⟨x,s,t,r,j,w,k,_⟩ := g.live u
  have f := (q s).2
  unfold Upper.Entry.elapsed at f
  rw [t,r,j,w,k] at f
  exact f.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

/-! Charge the actual upper program on the active branch and return the neutral mask on the empty branch. -/
theorem crown_paid (e : 0 < δ) (q : CertifiedPage.Solves δ p₀ p l)
    (g : ∀ i, Supported δ p₀ (β₁ i) (m₁ i) (N₁ i) (d₁ i) (X i) (Y i)) :
    Paid F X (fun i => crownMask p (X i)) (fun i =>
      outputTime δ (β₁ i) (m₁ i) (N₁ i) (d₁ i) (X i) (crownMask p (X i))) := by
  let W (i : I) := outputTime δ (β₁ i) (m₁ i) (N₁ i) (d₁ i) (X i) (crownMask p (X i))
  have a (i : I) : (size (X i):ℝ)+1 ≤ W i :=
    (add_le_add (Nat.cast_le.mpr (g i).cap) le_rfl).trans (top_margin e (g i).pos _ _ _ _ _)
  have b : Budget W := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (a i)
  apply Paid.split (p:=fun i => enter (X i)) b ((paid_enter.pull X).mono a)
  · refine ⟨p,l,fun i => ?_⟩
    change (p.run (X i)).1 = crownMask p (X i) ∧ ((p.run (X i)).2:ℝ) ≤
      l*outputTime δ (β₁ i) (m₁ i) (N₁ i) (d₁ i) (X i) (crownMask p (X i))
    rw [crownMask,ite_eq_left i.property]
    exact ⟨rfl,(g i).active q i.property⟩
  have z : Fixed F (fun _ : Argument F => blank F) :=
    (Fixed.lit 0).pair (((Fixed.lit 0).empty).pair (Fixed.bit false).empty)
  let J := {i // enter (X i) ≠ true}
  exact (z.paid (fun i : J => X i) (T:=fun i : J => W i) (fun i => b i)).congr
    fun i => (ite_eq_right i.property).symm

/-! Feed the actual two ordinary masks through the fixed root positions and debit the scan of every position. -/
section
open Ordinary
variable {z : I → Pair F}

def runTop (p : Solver F) (x : Pair F) := crownMask p (prepared x)

theorem prepare_paid (e : 0 < δ) (q : CertifiedPage.Solves δ p₀ p l)
    (g : ∀ i, Supported δ p₀ (β₁ i) (m₁ i) (N₁ i) (d₁ i) (prepared (z i)) (Y i)) :
    Paid F z (fun i => runTop p (z i)) (fun i =>
      outputTime δ (β₁ i) (m₁ i) (N₁ i) (d₁ i) (prepared (z i)) (runTop p (z i))) := by
  refine Paid.seq ((paid_feed.pull z).mono ?_) (crown_paid e q g)
  intro i
  have s : size (feed (z i).1 (z i).2) ≤ N₁ i := (g i).cap
  rw [size_feed] at s
  exact (add_le_add (Nat.cast_le.mpr s) le_rfl).trans (top_margin e (g i).pos _ _ _ _ _)

abbrev TopInstance (F : Type) := Pair F × (Return F → Prop) × ℝ × ℕ × ℕ × ℕ

def admits (δ : ℝ) (p₀ : Solver F) (z : TopInstance F) :=
  Supported δ p₀ z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 (prepared z.1) z.2.1

def certify (δ : ℝ) (p₀ : Solver F) (t : Code F (Pair F) (Return F)) (K : ℕ) :=
  ∀ {β m N d a C}, Supported δ p₀ β m N d (prepared a) C →
    C (t.run a).1 ∧ ((t.run a).2:ℝ) ≤ K * outputTime δ β m N d (prepared a) (t.run a).1

end

/-! Construct the root and subtree programs once for the field and exponent. The bound uses the mask returned by the same run. -/
theorem top_program (F : Type) [Field F] [DecidableEq F] (e : 0 < δ) :
    ∃ (p₀ : Solver F) (l : ℕ) (t : Code F (Pair F) (Return F)) (K : ℕ),
      HandlesTime δ p₀ l ∧ certify δ p₀ t K := by
  obtain ⟨p₀,l,b⟩ := time_program F e
  obtain ⟨p,k,q⟩ := CertifiedPage.program e b
  let J := {z : TopInstance F // admits δ p₀ z}
  obtain ⟨t,K,s⟩ := prepare_paid (I:=J) (z:=fun i : J => i.val.1)
    (β₁:=fun i : J => i.val.2.2.1) (m₁:=fun i : J => i.val.2.2.2.1)
    (N₁:=fun i : J => i.val.2.2.2.2.1) (d₁:=fun i : J => i.val.2.2.2.2.2)
    (Y:=fun i : J => i.val.2.1) e q (fun i : J => by exact i.property)
  refine ⟨p₀,l,t,K,b,?_⟩
  intro β m N d a C h
  obtain ⟨r,u⟩ := s ⟨(a,C,β,m,N,d),h⟩
  change (t.run a).1 = runTop p a at r
  rw [r]
  exact ⟨h.right q,u⟩

end

end NR53.Recovery.Book
