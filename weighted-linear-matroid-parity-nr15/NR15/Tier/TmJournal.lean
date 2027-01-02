import NR15.Tier.TlJournal
import NR53.InitLabPeriodNormalize
import NR15.Root.MdPressed
import NR15.Root.MdBallot
import NR15.Root.MdStature
import NR53.InitLabPeriodShipping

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

abbrev rawBoard (n d : ℕ) (v : Grid F) : Flip.Board F := (n,Retie.lit n d,v)

abbrev test (n d : ℕ) (v : Grid F) (κ : Replace.Packet F) (fees : Mem ℤ)
    (names : Mem ℕ) (virtual : Mem Bool) : Wave F :=
  (((rawBoard n d v,fees),κ),(names,virtual),(fun _ => false),(fun _ => false))

abbrev applyIdle (n d : ℕ) (κ : Replace.Packet F) (fees : Mem ℤ) : Pages.Operand F :=
  (Retie.lit n d,renew n κ fees)

structure Verified (n d : ℕ) (κ : Replace.Packet F) (fees : Mem ℤ)
    (M : Mem (Pile F)) (l : ℕ) : Prop where
  valid : Pages.OpenInput (Retie.lit n d) (renew n κ fees) []
  uses : Balance.Uses n (renew n κ fees).1 M
  bound : Pages.Compressed.Bounded M n l

theorem Verified.sound {M₀ : Mem (Pile F)} (t : Verified n a₀ κ fees M₀ depth₀) :
    Forest.Splice.Sound n (shortOutput (applyIdle n a₀ κ fees)) :=
  ⟨rfl,survey_blocks t.valid,survey_correct_spots t.valid⟩

set_option maxHeartbeats 1300000 in
theorem verify
    (d : Wave.Ready (test n a₀ V₀ κ fees names virtual) false γ r root π p (rowBits n a₀)
      P A₀ K ∅ [])
    (away : Refill.Partners γ.zone)
    (src : Observed.Source n a₀ x)
    (tr : Reduce.Peel.Trace n (logbook x) κ)
    (pad : Padded n κ) :
    Verified n a₀ κ fees (Uncut.thin x).2 (Roll.depth (Roll.layer x)) := by
  let z := test n a₀ V₀ κ fees names virtual
  have b := d.tape.clean.build
  have h₀ := b.good.sound.empty
  have fee : (0:ℤ) + weight p [] = 0 := by simp [weight]
  have h : vac (K.C (term F (([] : List (Fin n)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil,show term F ([] : List (Fin n)) = 1 from rfl,one_mul,Form.one,map_one]
    exact one_ne_zero
  have ch : Chose ∅ γ.zone A₀ 1 := ⟨[],by simp,fun i => by simp,b.confined.one.symm⟩
  have piv : (Flip.build z.flipArg).2.1.1 = 0 :=
    d.pivots (Z:=[]) (fun i => by simp) (by simp)
  have rows : gather (Flip.build z.flipArg) = fun _ _ => 0 := by
    rw [Branched.gather,piv]
    rfl
  have je : z.job = renew n κ fees := by
    rw [Wave.job,rows]
    rfl
  have w : Pages.OpenInput (Retie.lit n a₀) z.job [] := by
    refine ⟨d.surveyed away h₀ fee h ch (Z:=[]) List.nodup_nil (fun i => iff_of_false List.not_mem_nil id),?_,pad⟩
    obtain ⟨L,xs,p,r,t⟩ := src.compact tr
    exact ⟨L,xs,p,r,t⟩
  rw [je] at w
  obtain ⟨xs,y,g⟩ := src.usage tr
  refine ⟨w,⟨xs,y,g⟩,?_⟩
  intro i b
  let y := Roll.layer x
  let j : Fin y.1.1.1 := ⟨i,b.trans_eq src.rapid.size.symm⟩
  rw [Roll.depth,totalN]
  exact single_le_sum (f:=fun i : Fin y.1.1.1 => (y.2.2 i.val).2.1)
    (fun i _ => Nat.zero_le _) (mem_univ j)

theorem Shaved.projected (b : Shaved root μ π p s γ P A₀ κ R₀ ζ Q A₁)
    {board : Flip.Board F}
    (w : Flip.Encodes board (physical (forestForm K A₀)) χ)
    (y : ∀ i, χ (μ i) = χ i) :
    Flip.Encodes (Reduce.Peel.output board R₀.2.1) (physical (forestForm K A₁)) χ := by
  rw [b.stored K]
  have ok : Reduce.Peel.Good μ (fun i : Fin n => (R₀.2.1 i.val).2) R₀.2.1 :=
    fun i => ⟨rfl,b.valid i⟩
  exact ok.result w (by_pair_at ..) (Repair.transport_alt _ w.alt) y

end Release
end NR53.Repair.Actual.Middle.Veil
