import NR15.Port.InOrder
import NR15.Tier.TnJournal
import NR15.Flag.LobbyStored
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Postorder NR53.Branched.Reduce.Peel
variable {S : Selection m} {J : Selection p} {w : Fin p → ℤ} {L : Prices m h}
  {e : Reprice.Task (Ordinary.Name p S) n} {i : Fin n} {z : Depot F}
  {y : Tableau F} {v : Addr} {l : Ordinary.Answer} {M : Mat F m p}
  {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
  {A B : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ μ : Replace.Packet F}
  {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C : Matrix (Fin n) (Fin n) F}
  {Y : Restart.Labels} {bits : Mem Bool}
open NR15.Root.Weave NR53.Repair.Actual.Middle.Veil.Release
open NR53.Branched.Restitch NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed

abbrev examine (n : ℕ) (y : Tableau F) (κ : Replace.Packet F) (Y : Restart.Labels) : Wave F :=
  ((((n,y.1.2),y.2),κ),(localIndex Y,fun _ => false),fun _ => false,fun _ => false)

abbrev idle (n : ℕ) (y : Tableau F) (κ : Replace.Packet F) : Pages.Operand F :=
  (y.1.2.1,renew n κ y.2)

theorem InOrder.exam (u : InOrder e y τ κ α P A₀ A) (g : Identified Y e)
    (a : Holds M w L J S (layout e) d v l y) :
    Wave.Ready (examine n y κ Y) false (raw α) (Own e) id (leafFees n y) τ (leafBits n y)
      P A₀ A ∅ [] := by
  refine ⟨raw_kept u.tape _,u.length.trans (raw_nodes _).symm,raw_uniform u.side,u.legal,?_,?_,
    fun _ => rfl,g.owner,fun i => iff_of_false Bool.false_ne_true (raw_ground α i),
    fun i => iff_of_false Bool.false_ne_true id,fun i => iff_of_false Bool.false_ne_true List.not_mem_nil,
    List.nodup_nil,fun _ h => False.elim (List.not_mem_nil h),Set.empty_subset _,
    own_fixed _,raw_labels (fixed_real u.pairs).1 _,raw_prices (pair_even u.pairs a.cost) _,
    raw_lasts _ _ _⟩
  · rw [raw_full]
    exact u.blank
  obtain ⟨C,s,_,j,_⟩ := a.form
  rw [u.reads,same_board j]
  change Flip.Encodes (n,y.1.2) C (leafBits n y)
  have b : leafBits n y = s := funext j.color
  have h : (n,y.1.2) = y.1 := Prod.ext j.size.symm rfl
  rw [h,b]
  exact j

variable [NeZero n]

theorem survey (g : Wave.Ready (examine n y κ Y) false c r ρ π τ (leafBits n y)
    P A₀ A ∅ []) (away : Partners c.zone)
    (pad : Padded n κ) (small : Bands.Compact n y.1.2.1 κ) :
    Pages.OpenInput y.1.2.1 (renew n κ y.2) [] := by
  let z₀ := examine n y κ Y
  have b := g.tape.clean.build
  have h₀ := b.good.sound.empty
  have fee : (0:ℤ) + weight τ [] = 0 := by simp [weight]
  have h : vac (A.C (term F (([] : List (Fin n)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil,show term F ([] : List (Fin n)) = 1 from rfl,one_mul,Form.one,map_one]
    exact one_ne_zero
  have ch : Chose ∅ c.zone A₀ 1 := ⟨[],by simp,fun i => by simp,b.confined.one.symm⟩
  have piv : (Flip.build z₀.flipArg).2.1.1 = 0 :=
    g.pivots (Z:=[]) (fun i => by simp) (by simp)
  have rows : gather (Flip.build z₀.flipArg) = fun _ _ => 0 := by
    rw [Branched.gather,piv]
    rfl
  have je : z₀.job = renew n κ y.2 := by
    rw [Wave.job,rows]
    rfl
  have w₀ : Pages.OpenInput y.1.2.1 z₀.job [] :=
    ⟨g.surveyed away h₀ fee h ch (Z:=[]) List.nodup_nil (fun i => iff_of_false List.not_mem_nil id),
      small,pad⟩
  rw [je] at w₀
  exact w₀


end NR15.Port
