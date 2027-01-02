import NR15.Tier.TqJournal
import NR53.InitLabPeriodNormalize
import NR15.Root.MdPressed
import NR15.Root.MdBallot
import NR15.Root.MdStature
import NR53.InitLabPeriodShipping
import NR15.Tier.SvSizes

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

variable {w₀ : ℕ}

theorem economy (s : Observed.Source n a₀ x) (t : Reduce.Peel.Trace n (logbook x) κ) :
    Forest.Economy n (Retie.lit n a₀) κ :=
  Forest.economy_of_trace (by rw [Retie.lit_bits];exact s.organized) t

theorem short_enough (s : Observed.Source n a₀ x) (t : Reduce.Peel.Trace n (logbook x) κ) :
    κ.1 ≤ 10*n :=
  (economy s t).width (e:=Function.Embedding.refl (Fin n)) (c:=0) (l:=κ.1)
    (Nat.zero_add _).le (fun _ _ _ i _ => ⟨i,rfl⟩) (NeZero.pos _)

namespace Room
variable (b : Room n a₀ N₀ h₀ x)
include b

theorem area : Reduce.Peel.area (rawBoard n a₀ V₀) ≤ time N₀ h₀ := by
  have t : Reduce.Peel.height (rawBoard n a₀ V₀) = a₀ :=
    ((enumerate_spec (Retie.lit n a₀) n).named (P:=Bands.rowSet n (Retie.lit n a₀))
      (fun i => by simp [Bands.rowSet]) (Observed.row_count b.rank)).1
  rw [Reduce.Peel.area,t]
  change (((a₀:ℝ)+1)*(n+1) ≤ (Bar.charge N₀ h₀ (h₀*h₀):ℝ))
  suffices (a₀+1)*(n+1) ≤ Bar.charge N₀ h₀ (h₀*h₀) by exact_mod_cast this
  rw [Nat.mul_comm,Bar.charge]
  have v := b.width
  have y := b.cap
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  gcongr <;> omega

theorem allow (s : Observed.Source n a₀ x)
    (t : Reduce.Peel.Trace n (logbook x) κ)
    (v : Pages.OpenInput (Retie.lit n a₀) (renew n κ fees) [])
    (z : Stature n (rowBits n a₀) a₁ w₀ κ)
    (l : 4*a₁+5+w₀ ≤ h₀) :
    Canvas.Allowance (applyIdle n a₀ κ fees) 0 N₀ h₀ (4*a₁+5+w₀) (Roll.depth (Roll.layer x)) := by
  have cap := b.cap
  have u := b.width
  have r := b.rank
  have count := short_enough s t
  refine ⟨Pages.LocalPath.shallow v ?_,?_,?_,l,b.fit,
    count.trans (by omega),b.log s⟩
  · change Stature n (colors n (Retie.lit n a₀)) a₁ w₀ (boundPacket n κ)
    rw [Retie.lit_bits]
    exact z.bounded
  · change Canvas.slots #(Bands.rowSet n (Retie.lit n a₀)) 0 ≤ _
    rw [Observed.row_count r]
    unfold Canvas.slots Canvas.runs
    omega
  · change n + 2 * Canvas.runs #(Bands.rowSet n (Retie.lit n a₀)) 0 + 1 ≤ _
    rw [Observed.row_count r]
    unfold Canvas.runs
    omega

end Room

structure Permission (n d N h g : ℕ) (x : Cabinet F) : Prop where
  source : Observed.Source n d x
  size : Room n d N h x
  verified : Verified n d (Observed.stack n x).1 (Observed.stack n x).2.2
    (Uncut.thin x).2 (Roll.depth (Roll.layer x))
  canvas : Canvas.Allowance (parcel n d x) 0 N h g (Roll.depth (Roll.layer x))

theorem Dispatched.permit
    (d : Dispatched n a₀ x root μ V₀ names virtual γ P A₀ K ζ Q A₁ q P₂ A₂ K₁)
    (s : Observed.Source n a₀ x) (r : Room n a₀ N₀ h₀ x)
    (z : Stature n (rowBits n a₀) a₁ w₀ (Observed.stack n x).1)
    (l : 4*a₁+5+w₀ ≤ h₀) :
    Permission n a₀ N₀ h₀ (4*a₁+5+w₀) x :=
  ⟨s,r,d.license,r.allow s d.shaved.trace d.license.valid z l⟩

end Release
end NR53.Repair.Actual.Middle.Veil
