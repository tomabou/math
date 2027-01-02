import NR15.Tier.TpJournal
import NR53.InitLabPeriodNormalize
import NR15.Root.MdPressed
import NR15.Root.MdBallot
import NR15.Root.MdStature
import NR53.InitLabPeriodShipping
import NR15.Tier.SvSizes
import NR53.TieLabMidReaderTickets

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period

variable [NeZero n] {x : Cabinet F} {V : Grid F} {τ : Account n}
  {J : Matrix (Fin n) (Fin n) F}
  {H U : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {Y : H → FamilyOut F (Fin n)} {W : Set H}

open Spin.Fold Spin.Deferred.Mixed Spin.Deferred.Nested Branched
variable {r μ : Fin n → Fin n} {xs : List (Slip F (Fin n))} {ζ : Upper (Fin n)}

open Actual.Gauge Reduce.Peel
variable {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {κ : Replace.Packet F}

variable {l m₀ : ℤ}

open NR15.Tier.Track Postorder Branched.Restitch NR15.Root.Mid
variable {χ : Fin n → Bool} {q : Fin n → ℤ}
    {K₁ H₁ : Form F (Fin n → F)} {U₁ : Ext F (Fin n → F)}

open Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open Branched.UpperFile Contacts.Remap
variable {a₀ depth₀ : ℕ} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}

open NR15.Root NR15.Root.Weave
variable {f : Fin n → Fin n}

variable {P₂ : FamilyOut F (Fin n)}
  {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15 Phys.Reader.Collect.Splitter Phys.Bands
variable {N₀ h₀ l₀ a₁ : ℕ}

theorem compressed_count
    (w : StageAt τ (fun _ => (0:Fin n)) x V J M)
    (len : (Repair.printed x).1 = (n,a₀))
    (ord : Bands.Ordered n x) (tr : Reduce.Peel.Trace n (logbook x) κ) :
    κ.1 ≤ 10*n := by
  have r := rootbook w
  obtain ⟨P,u⟩ := r.shelfFamily
  have q := Middle.shown (congrArg Prod.fst len) w.typed
  apply (Observed.trace_bound tr).trans
  refine Collect.compact_count (T:=P) (L:=Set.univ)
    (γ:=Hubs.side (small n x.1.1.1.1.1.2)) r.view r.valid
    (fun _ => Iff.rfl) (fun _ a => (a trivial).elim) q (fun _ y => u _ y.2) ?_
  intro k y
  have h := ord k
  rw [y.2] at h
  exact h

def time (N h : ℕ) : ℝ := Bar.charge N h (h*h)

structure Usage (n k : ℕ) (x : Cabinet F) : Prop where
  depth : ∀ i : Fin n, (piles n x i).2.1 ≤ 10*n + k*((n+1)*n+n)
  runs : Phys.Reader.Collect.runs n (Roll.layer x) ≤ (10+8*k)*n

inductive SizeBound (n N h : ℕ) (x : Cabinet F) : Prop
  | count : (logbook x).1 ≤ N*(h*h+1) → SizeBound n N h x
  | runs {k : ℕ} : 13*(n+1) ≤ N → k ≤ 16*(h*h) → Usage n k x → SizeBound n N h x

structure Room (n d N h : ℕ) (x : Cabinet F) : Prop where
  rank : d ≤ n
  cap : 8*d + 5 ≤ h*h
  width : 10*n+5 ≤ N
  fit : h*h ≤ N
  count : SizeBound n N h x

namespace Room
variable (b : Room n a₀ N₀ h₀ x)
include b

theorem linear : (n:ℝ) ≤ time N₀ h₀ :=
  Nat.cast_le.mpr (le_trans (by have := b.width;omega) (Bar.charged ..))

theorem one : 1 ≤ time N₀ h₀ :=
  (Nat.one_le_cast.mpr (NeZero.pos n)).trans b.linear

theorem log (s : Observed.Source n a₀ x) :
    logFactor (Roll.depth (Roll.layer x)) ≤ 8*logFactor N₀ := by
  apply Observed.log_bound
  rcases b.count with c | ⟨w,r,c⟩
  case runs k =>
    have q : Roll.depth (Roll.layer x) ≤ n*(10*n+k*((n+1)*n+n)) := by
      rw [Roll.depth,s.rapid.size,totalN]
      simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using!
        (sum_le_sum (s:=univ) (fun (i : Fin n) _ => c.depth i))
    exact (Nat.add_le_add_right q 2).trans (Middle.powers_four w (r.trans
      (Nat.mul_le_mul_left _ b.fit)))
  obtain ⟨vs,w,g⟩ := Collect.Balance.trace s.rapid
  have l : vs.length ≤ N₀*(N₀+1) := by
    rw [← w.1]
    exact c.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right b.fit _))
  have u := b.width
  let y := Roll.layer x
  have e : Roll.depth y ≤ n*(N₀*(N₀+1)) := by
    rw [Roll.depth,s.rapid.size,totalN]
    exact (sum_le_sum (g:=fun _ => N₀*(N₀+1)) fun i _ =>
      (traced_count (g i)).trans l).trans_eq (by simp)
  refine (Nat.add_le_add_right (e.trans (Nat.mul_le_mul_right _ (show n ≤ N₀ by omega))) _).trans ?_
  rw [← Nat.sub_eq_zero_iff_le]
  have : N₀*(N₀*(N₀+1))+2 ≤ (N₀+2)^4 := by
    rw [show (N₀+2)^4 = N₀*(N₀*(N₀+1))+2 + (N₀^4+7*N₀^3+23*N₀^2+32*N₀+14) by ring]
    omega
  omega

theorem actors (s : Observed.Source n a₀ x) :
    (Collect.Rapid.extract (Roll.layer x)).1 ≤ 165*(h₀*h₀+1)*N₀*logFactor N₀ := by
  let L := Roll.layer x
  have t := (s.rapid.cost (Roll.depth L+1) (Collect.start L)).1.trans (zero_add _).le
  rcases b.count with c | ⟨w,r,c⟩
  · rw [logbook,s.rapid.count] at c
    refine (t.trans (min_le_left _ _)).trans (c.trans ?_)
    rw [Nat.mul_comm N₀]
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (logFactor_pos _))
    gcongr; omega
  case runs k =>
    have f : Collect.funds n L ≤ (11+8*k)*n :=
      (Collect.funds_runs n L).trans ((Nat.add_le_add_right c.runs _).trans_eq (by ring))
    refine (t.trans (min_le_right _ _)).trans ((Nat.mul_le_mul f (b.log s)).trans ?_)
    rw [show (11+8*k)*n*(8*logFactor N₀) = (11+8*k)*(8*n)*logFactor N₀ by ring]
    gcongr <;> omega

theorem packed (s : Observed.Source n a₀ x) : (packedCount n x:ℝ) ≤ time N₀ h₀ := by
  rw [packedCount,show Actual.record (Uncut.thin x) = Collect.extract (Roll.layer x)
    from strip_extract (Roll.layer x),← s.rapid.same]
  apply Nat.cast_le.mpr
  refine (Reduce.count ..).trans ((b.actors s).trans ?_)
  rw [Bar.charge,show 165*(h₀*h₀+1)*N₀ = 165*N₀*(h₀*h₀+1) by ring]
  have l : logFactor N₀ ≤ (logFactor N₀+1)^2 :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  gcongr <;> omega

theorem reader (s : Observed.Source n a₀ x) :
    readerFee (Roll.layer x) ≤ time N₀ h₀ := by
  let L := Roll.layer x
  obtain ⟨R,u,y,z⟩ := s.organized
  have t := Collect.Traffic.total_events (lit:=Retie.lit n a₀) s.rapid
    ⟨R,u,y,by rw [Retie.lit_bits];exact z⟩
  rw [Observed.row_count b.rank] at t
  have e : eventCount L ≤ n*(2*a₀+2) + 2*(165*(h₀*h₀+1)*N₀*logFactor N₀) := by
    rw [eventCount,s.rapid.size]
    exact t.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (b.actors s)) _)
  have u := b.width
  refine le_trans (b:=Restart.openingLimit n a₀ (165*(h₀*h₀+1)*N₀*logFactor N₀) (Roll.depth L)) ?_
    (Bar.opening (by have := NeZero.pos n;omega) b.cap le_rfl (b.log s))
  · refine le_trans (b:=Restart.readLimit n a₀ (165*(h₀*h₀+1)*N₀*logFactor N₀) (Roll.depth L)) ?_
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by
        unfold Reduce.line;positivity)))
    simp only [readerFee,Restart.readLimit,Collect.Splitter.rate,firstView,s.rapid.size]
    change eventCount (Roll.layer x) ≤ _ at e
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))
end Room

end Release
end NR53.Repair.Actual.Middle.Veil
