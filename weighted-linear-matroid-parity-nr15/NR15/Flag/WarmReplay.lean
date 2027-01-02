import NR15.Flag.WarmAlternating
import NR15.Run.Guard
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}


namespace Warm

abbrev Control (F : Type) := ℕ × Mem ℕ × Cassette.History F
abbrev Work (F : Type) := Control F × ℕ × State F

def active (w : Work F) := decide (w.2.1 < w.1.1)
def ask (w : Work F) : Feed F × Mem ℕ :=
  ((((w.2.1,1,fun _ _ => 0),w.2.2),note w.1.2.2 w.2.1),w.1.2.1)
def click (δ : ℝ) (w u : Work F) (t : ℝ) :=
  active w = true ∧ u.1 = w.1 ∧ u.2.1 = w.2.1+1 ∧ repeatAt δ (ask w).2 (ask w).1 u.2.2 t

def replay (δ : ℝ) (a : Control F × State F) (v : State F) (t : ℝ) :=
  ∃ u, u+1 ≤ t ∧ Run.Walk (click δ) (a.1,0,a.2) (a.1,a.1.1,v) u a.1.1

variable {u v : Work F} {t : ℝ}
theorem click.ok (z : click δ u v t) : active u = true ∧ 1 ≤ t :=
  ⟨z.1,repeat_low z.2.2.2⟩

theorem paid_click (e : 0 < δ) : Bill F (click (F:=F) δ) := by
  apply Bill.uniform
  intro I x y T b
  have t : Budget T := fun i => (b i).ok.2
  have a := (show Fixed F (ask (F:=F)) by circuit).paid x t
  have f := a.seq ((paid_repeat e).paid (fun i => (b i).2.2.2))
  have r := Fixed.var.paid (F:=F) x t
  have z : Paid F x (fun i => (x i).2.1+1) T := (show Fixed F (fun u : Work F => u.2.1+1)
    by circuit).paid x t
  exact (r.fst.pair (z.pair f)).congr (fun i => by
    rw [← (b i).2.1,← (b i).2.2.1])

theorem replay.low {a : Control F × State F} {w : State F} (b : replay δ a w t) :
    1 ≤ t := by
  obtain ⟨u,k,p⟩ := b
  exact le_trans (le_add_of_nonneg_left ((Nat.cast_nonneg _).trans
    (p.sum (fun h => h.ok.2)))) k

theorem paid_replay (e : 0 < δ) : Bill F (replay (F:=F) δ) := by
  apply Bill.uniform
  intro I x y T b
  have t : Budget T := fun i => (b i).low
  choose u k w using b
  have s : Fixed F (fun a : Control F × State F => ((a.1,0,a.2),a.1.1)) := by circuit
  have l := (paid_click (F:=F) e).stop (test:=active) (by circuit) (fun h => h.ok)
  have g : Paid F x (fun i => ((x i).1,(x i).1.1,y i)) T :=
    (s.paid x t).seq (l.paid (fun i => ⟨_,_,w i,le_rfl,by simp [active],k i⟩))
  exact g.snd.snd

def tally (δ : ℝ) (K R h S L : ℕ) (p : Level.Sound N x) (q : Fold.Slot x) (n : ℕ) :=
  Replay.fee δ (S*h) L (4*S*S*(h*Ridge.rows p q false*n + 2*Ramp.area K R p q 0 n))

theorem tally_next (z : Chamber.Means δ p K R h S L J l) (X : Debt.Rule) :
    tally δ K R h S L p q n + Ramp.cash δ K R h S L p q X n 1 ≤
      tally δ K R h S L p q (n+1) := by
  have a : Ramp.account K R h p q X n 1 ≤ Ramp.area K R p q n 1 :=
    (Debt.ceiling ..).trans_eq (one_mul _)
  unfold tally Ramp.cash Replay.fee
  rw [← mul_add,← Nat.cast_add,← Nat.mul_add,← Nat.mul_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (Replay.factor_ge z.power z.top z.len))
  apply Nat.cast_le.mpr
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  rw [Ramp.area_add,zero_add,Ramp.units,mul_one,Nat.mul_succ]
  omega

theorem tally_zero (δ : ℝ) (K R h S L : ℕ) (p : Level.Sound N x) (q : Fold.Slot x) :
    tally δ K R h S L p q 0 = 0 := by
  simp [tally,Replay.fee,Ramp.area,Ramp.band,Debt.use]
end Warm
end NR15.Flag.Aux.Vessel
