import NR53.InitLabPeriodReaderBudget
import NR53.InitLabPeriodOrigins
import NR53.StreakHead
import NR53.TieLabObserveDepth
import NR53.InitLabPeriodArrangedSource

/-! The reader is linear in the local threshold and the upper depth up to logarithmic factors. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open Branched.UpperFile
variable {board : Flip.Board F} {flags : WaveFlags} {α₀ : ℕ}
open Repair Repair.Actual Phys.Reader.Collect.Splitter
variable {r₀ : ℕ} {y₀ : Departure F}

theorem read_room (N r H d : ℕ) :
    1 ≤ readBudget N r H d ∧
    (N:ℝ)*(d+1) ≤ readBudget N r H d ∧
    ((r:ℝ)+1)*(N+1) ≤ readBudget N r H d := by
  unfold readBudget
  refine ⟨?_,?_,?_⟩ <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem read_units (N r H d : ℕ) :
    (readerUnits N H d:ℝ) ≤ 1000*readBudget N r H d := by
  unfold readerUnits readBudget
  push_cast
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem read_max (N r H d : ℕ) :
    (((N+12*(2*readerUnits N H d)+4)*(9*logFactor (200*N)):ℕ):ℝ) ≤
      200000*readBudget N r H d := by
  unfold readerUnits readBudget
  push_cast
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem ReaderBound.reader (q : ReaderBound n α₀ H d N x₀) (r : ℕ) :
    readerFee (Roll.layer x₀) ≤ 200000*readBudget N r H d := by
  have h₁ := q.events
  have h₂ := q.log
  have w := q.width
  have g : logFactor n ≤ logFactor (200*N) := logFactor_mono (by omega)
  refine le_trans ?_ (read_max N r H d)
  simp only [readerFee,Splitter.rate,firstView,q.source.rapid.size]
  exact Nat.cast_le.mpr (Nat.mul_le_mul (by omega) (by omega))

/-! The projection time and output certify a uniform sparse program with no access to full contact columns. -/
structure Dispatch (x : Departure F) (r H d N : ℕ) : Prop where
  lower : ReaderBound x.1.1.1.1.1 x.1.2.1.1.1.1.1.2 H d N (x.1.1.strip x.1.2)
  clipped : ∀ j < x.1.1.1.1.1, x.1.1.virtual j = true → (x.1.2.2 j).2.1 ≤ d
  width : x.2.1.1 ≤ N
  rank : Reduce.Peel.height x.2.1 ≤ r

theorem Dispatch.area (u : Dispatch y₀ r₀ H d N) :
    Reduce.Peel.area y₀.2.1 ≤ readBudget N r₀ H d := by
  refine le_trans ?_ (read_room N r₀ H d).2.2
  unfold Reduce.Peel.area Reduce.line
  exact mul_le_mul (by gcongr; exact u.rank) (by gcongr;exact u.width)
    (by positivity) (by positivity)

theorem dispatch_paid (x : I → Departure F) (r H d N : I → ℕ)
    (u : ∀ i, Dispatch (x i) (r i) (H i) (d i) (N i)) :
    Paid F (fun i => (((x i).1.1,Uncut.thin (x i).1.2),(x i).2))
      (fun i => shipping (x i).1.1.1.1.1 (x i)) (fun i => readBudget (N i) (r i) (H i) (d i)) := by
  let b := fun i => readBudget (N i) (r i) (H i) (d i)
  let t := fun i => 200000*b i
  have g : Budget b := fun i => (read_room ..).1
  have l (i) : b i ≤ t i := le_mul_of_one_le_left (zero_le_one.trans (g i)) (by norm_num)
  have k (i) : ((x i).1.1.1.1.1:ℝ)*((d i+1:ℕ):ℝ) ≤ t i := by
    push_cast
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (u i).lower.width)
      (by positivity)).trans ((read_room ..).2.1.trans (l i))
  have c (i) : (packedCount (x i).1.1.1.1.1 ((x i).1.1.strip (x i).1.2):ℝ) ≤ t i :=
    (Nat.cast_le.mpr (u i).lower.packed).trans ((read_units ..).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans (g i))))
  exact (paid_shipping x d (fun i => (g i).trans (l i))
    (fun i => (u i).lower.source) (fun i => (u i).clipped) k
    (fun i => (u i).area.trans (l i)) (fun i => (u i).lower.reader _) c).grow
    200000 (by intro i;norm_num [t,b])

end

/-! Clipping a virtual marker cannot cost more reading time than its bounded upper segment. -/
section
open Finset Front Phys Phys.Reader Phys.Reader.Collect Phys.Roll
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H d D t N : ℕ}
  {x y z : Cabinet F} {c : Stock F} {i : Fin n} {μ ρ : Fin n → ℕ}

namespace Prior
variable (v : Prior n N c x y) (e : c.1.1.1 = n)
  (l : Locked D t (fun i : Fin n => c.mark i.val) ρ y)
  (u : t < D+2) (w : 5*D+2 ≤ d)

include v l u w

theorem upper (i : Fin n) (b : c.virtual i.val = true) :
    (y.2 i.val).2.1 ≤ d := by
  obtain ⟨h,g⟩ := (l.time i).height (l.depth i) u
  have f := v.virtual i b
  omega

include e

theorem stays (i : Fin n) :
    ((c.strip y).2 i.val).2.1 ≤ 200*(N+1)^2 + d := by
  change (piles n (c.strip y) i).2.1 ≤ _
  rw [Stock.strip_at e,clip_height]
  by_cases b : c.virtual i.val = true
  · exact (Nat.sub_le ..).trans ((v.upper l u w i b).trans (Nat.le_add_left _ _))
  have g := (l.time i).height (l.depth i) u
  have h := (v.height i b).trans (v.depth i)
  unfold piles
  omega

theorem score (i : Fin n) :
    scoreAt (Roll.layer (c.strip y)) i ≤ scoreAt (Roll.layer x) i + d + 1 := by
  let a := fun z : Cabinet F => z.1.1.1.1.2.1 i.val
  change Pile.leads (piles n (c.strip y) i) i.val (a y) ≤
    Pile.leads (x.2 i.val) i.val (a x) + d + 1
  rw [Stock.strip_at e]
  by_cases b : c.virtual i.val = true
  · have h := leads_budget (x.2 i.val) (clipped i.val (c.virtual i.val) (piles n y i))
      0 i.val (a y) (a x) (Nat.zero_le _) (by simp)
    rw [clip_height] at h
    have j := v.upper l u w i b
    unfold piles at h ⊢
    omega
  rw [clipped,ite_eq_right b]
  have h := leads_budget (x.2 i.val) (y.2 i.val) (c.mark i.val) i.val
    (a y) (a x) (v.height i b) (v.fixed i b)
  have g := (l.time i).height (l.depth i) u
  unfold piles
  omega

theorem allowance (p : n ≤ N) :
    Collect.funds n (Roll.layer (c.strip y)) ≤ 100*N*(d+1) := by
  have q := sum_le_sum (s:=univ) (fun i _ => v.score e l u w i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul,mul_one] at q
  have h : Collect.mass n (Roll.layer (c.strip y)) ≤ Collect.mass n (Roll.layer x) + n*d + n := q
  have a := (Collect.funds_runs n (Roll.layer (c.strip y))).trans
    (Nat.add_le_add_right ((Collect.runs_mass _ _).trans h) n)
  have b := v.count
  have j : 2*N ≤ N*d := by nlinarith
  nlinarith [Nat.mul_le_mul_right d p]

end Prior

/-! Past piles of quadratic height and the live upper limit imply the required logarithmic bound on all probes. -/
section
open Repair.Actual

theorem Prior.depth_limit (v : Prior n N c x y) (e : c.1.1.1 = n)
    (l : Locked D t (fun i : Fin n => c.mark i.val) ρ y)
    (u : t < D+2) (w : 5*D+2 ≤ d) (s : n ≤ N) (p : d ≤ 100*(N+1))
    (m : (Roll.layer (c.strip y)).1.1.1 = n) :
    logFactor (Roll.depth (Roll.layer (c.strip y))) ≤ 8*logFactor (200*N) := by
  have q : Roll.depth (Roll.layer (c.strip y)) ≤ n * (200*(N+1)^2+d) := by
    rw [Roll.depth,totalN,m]
    have r := sum_le_sum (s:=univ) (fun i _ => v.stays e l u w i)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at r
    exact r
  apply Observed.log_bound
  apply le_trans (Nat.add_le_add_right (q.trans
    (Nat.mul_le_mul s (Nat.add_le_add_left p _))) 2)
  nlinarith [Nat.zero_le (N^4),Nat.zero_le (N^3),Nat.zero_le (N^2)]

end

end

/-! The old directory and the untouched lower piles give the exact inputs of the paid projection. -/
section
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open Branched.UpperFile
variable {board : Flip.Board F} {flags : WaveFlags} {α₀ : ℕ}
open Repair Repair.Actual Phys.Reader.Collect.Splitter
variable {r₀ : ℕ} {y₀ : Departure F}
variable {old : Cabinet F} {ρ : Fin n → ℕ} {h : ℕ}

theorem Prior.dispatch
    (v : Prior n N c old x₀) (e : c.1.1.1 = n)
    (l : Locked h t (fun i : Fin n => c.mark i.val) ρ x₀)
    (u : t < h+2) (b : 5*h+2 ≤ d) (p : d ≤ 100*(N+1))
    (size : n ≤ N)
    (q : Observed.Source n x₀.1.1.1.1.1.2 (c.strip x₀))
    (y : Stature n (rowBits n x₀.1.1.1.1.1.2) H d (extract (Roll.layer (c.strip x₀))))
    (board₀ : Flip.Encodes board C γ)
    (rank : Fintype.card {i // γ i = true} ≤ r₀)
    (flags : WaveFlags) :
    Dispatch ((c,x₀),board,flags) r₀ H d N := by
  refine ⟨?_,?_,board₀.size.trans_le size,(Reduce.Peel.high board₀).trans_le rank⟩
  · change ReaderBound c.1.1.1 x₀.1.1.1.1.1.2 H d N (c.strip x₀)
    rw [e]
    exact ⟨q,size,v.allowance e l u b size,v.depth_limit e l u b size p q.rapid.size,y⟩
  intro j y k
  exact v.upper l u b ⟨j,y.trans_eq e⟩ k

theorem Dispatch.ready
    (v : Dispatch ((c,x₀),board,flags) r₀ H d N) (e : c.1.1.1 = n)
    (b : Flip.Encodes board C (rowBits n x₀.1.1.1.1.1.2)) (dim : 0 < r₀) (max : r₀ ≤ N)
    (tr : Reduce.Peel.Trace n (extract (Roll.layer (c.strip x₀))) (Observed.stack n (c.strip x₀)).1)
    (sz : (Observed.stack n (c.strip x₀)).1.1 ≤ 10*n) :
    let z := c.strip x₀
    let a := waveAt n board (Observed.stack n z) flags
    Wave.Stock a (rowBits n x₀.1.1.1.1.1.2) (Uncut.thin z).2
      (Roll.depth (Roll.layer z)) r₀ N ∧
      Stature n (Bands.colors n a.board.2.1) H d a.job.1 := by
  have p : ReaderBound c.1.1.1 x₀.1.1.1.1.1.2 H d N (c.strip x₀) := v.lower
  rw [e] at p
  exact ⟨ready_stock b p.source tr sz p.width dim max
    (le_trans (Reduce.Peel.high b).symm.le v.rank) p.log (bounded_by_total p.source) _,
    stature_wave b p.height tr⟩

/-! Build the exchange input using only the invariants retained by the mixed reconstruction. -/
theorem Stock.ReadyOn.dispatch_of_arranged
    (g : c.ReadyOn x₀ t₁ (rowBits n x₀.1.1.1.1.1.2) R S₀ H d)
    (r : Physical w c (Wedge.home R) (Front.paint n x₀.1.1) (Stock.axisPrice n x₀)
      (Stock.scope R S₀) Q t₁ C D₀.B f x₀)
    (z : Stacked R x₀ pieces)
    (v : Prior n N c old x₀)
    (l : Locked h t (fun i : Fin n => c.mark i.val) ρ x₀)
    (u : t < h+2) (b : 5*h+2 ≤ d) (p : d ≤ 100*(N+1))
    (size : n ≤ N)
    (o : Arranged n c x₀) (sum : ∀ i, Pile.Sums i.val (piles n x₀ i))
    (board₀ : Flip.Encodes board C (rowBits n x₀.1.1.1.1.1.2))
    (rank : Fintype.card {i // rowBits n x₀.1.1.1.1.1.2 i = true} ≤ r₀)
    (flags : WaveFlags) :
    Dispatch ((c,x₀),board,flags) r₀ (H+2) d N :=
  v.dispatch r.width l u b p size (Stock.source_of_arranged z r o sum) (g.stature r z)
    board₀ rank flags

theorem Stock.wave_length_of_arranged
    (r : Physical w c (Wedge.home R) (Front.paint n x₀.1.1) (Stock.axisPrice n x₀)
      (Stock.scope R S₀) Q t₁ C D₀.B f x₀)
    (z : Stacked R x₀ pieces) (o : Arranged n c x₀)
    (tr : Reduce.Peel.Trace n (extract (Roll.layer (c.strip x₀))) b₀) :
    b₀.1 ≤ 10*n := by
  refine r.arranged_quota (Stock.roll_shows c z) (γ:=Hubs.side (small n x₀.1.1.1.1.1.2)) ?_ tr
  intro k e
  rw [Phys.Reader.segment R e.2]
  have a := (arranged_iff z.root.data).mp o (R.ofAxis k)
  rw [show R.hub (R.ofAxis k) = k from e.2] at a
  exact a

end

end NR53.Branched.Rescan.Period
