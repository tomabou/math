import NR15.Root.MdThinPay
import NR53.TieLabBlockExtend
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Thin
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

variable {X Y : Grid F} {j₀ : ℕ} {M : ℕ}

open NR15.Root.Tidy
variable {b₀ m₀ : Mem Bool} {L : Hull.Layers}
local notation "pick₀" => unmarked n κ μ b₀ N H a
local notation "χ₀" => fun i : Fin n => b₀ i.val

local notation "U₀" => chain (Reel.step n κ) (pick₀) (Prod.fst κ)
variable {pick : ℕ → Prop}
theorem through_graded (r : Raw n χ κ D p₀)
    (v : Alt K) (w : Graded K χ Bool.not) (pick : ℕ → Prop) (z : t ≤ κ.1) :
    Graded (through κ pick K t) χ Bool.not := by
  induction t with
  | zero => rw [start_at];exact w
  | succ t ih =>
    have g := ih (Nat.le_of_succ_le z)
    by_cases h : pick t
    · intro i j e
      by_contra d
      have b : t < κ.1 := z
      rw [through_step r v b h] at e
      have l : through κ pick K t i j = 0 := Classical.byContradiction (fun o => d (g i j o))
      have s : Old.delta n κ t i * through κ pick K t (Old.pin n κ t) j = 0 := by
        by_contra a
        exact d ((g _ _ (right_ne_zero_of_mul a)).trans
          (congrArg Bool.not ((r.proper b).color i (left_ne_zero_of_mul a)).symm))
      have q : Old.delta n κ t j * through κ pick K t i (Old.pin n κ t) = 0 := by
        by_contra a
        exact d (((r.proper b).color j (left_ne_zero_of_mul a)).trans
          (g _ _ (right_ne_zero_of_mul a)))
      rw [Slice.changed,l,s,q,sub_zero,sub_zero] at e
      exact e rfl
    rw [Slice.through,skipped h]
    exact g

theorem supported {C : Set (Fin n)} (r : Raw n χ κ D p₀)
    (v : ∀ t < κ.1, pick t → Old.area n κ t ⊆ C) (w : l ≤ κ.1) :
    Forest.Block C (chain (Reel.step n κ) pick l) ∧
    Forest.Block C (chain (Reel.step n κ) pick l)⁻¹ := by
  have iden : Forest.Block C (1 : Matrix (Fin n) (Fin n) F) := by
    intro i j f
    simp at f
  induction l with
  | zero =>
    rw [Filtered.empty,inv_one]
    exact ⟨iden,iden⟩
  | succ t ih =>
    have h := ih (Nat.le_of_succ_le w)
    by_cases y : pick t
    · have e (x : Fin n → F) (s : ∀ i, x i ≠ 0 → i ∈ Old.area n κ t) :
          Forest.Block C (changeAt (Old.pin n κ t) x) := by
        rw [Forest.Block,changeAt,add_sub_cancel_left]
        intro i j d
        rw [Matrix.vecMulVec_apply] at d
        have a := (r.proper w).pivot
        refine ⟨v _ w y (s i (left_ne_zero_of_mul d)),?_⟩
        by_cases b : j = Old.pin n κ t
        · exact b.symm ▸ v _ w y a
        exact ((right_ne_zero_of_mul d) (Pi.single_eq_of_ne b _)).elim
      rw [taken y,Matrix.mul_inv_rev,Reel.step,invert_change (r.proper w).diag]
      exact ⟨h.1.same (e _ (r.proper w).inside),(e _ (fun i a =>
        (r.proper w).inside i (by simpa using a))).same h.2⟩
    rw [skipped y]
    exact h

theorem safe (r : Raw n χ κ D p₀) :
    Forest.Block {i | ¬μ i} (U₀) ∧ Forest.Block {i | ¬μ i} (U₀)⁻¹ :=
  supported (pick:=pick₀) (C:={i | ¬μ i}) r (fun _ _ h i y g => h.2 ⟨i,y,g⟩) le_rfl

omit [NeZero n] in
theorem entry {C : Set (Fin n)} (e : Forest.Block C A) (v : i ∉ C) (j : Fin n) :
    Repair.transport A B i j = (A *ᵥ B i) j := by
  have h (l : Fin n) : (A*B) i l = B i l := by
    rw [Matrix.mul_apply]
    simp_rw [e.outer (Or.inl v)]
    exact congrFun (congrFun (one_mul B) i) l
  rw [Repair.transport,mul_apply,mulVec,dotProduct]
  simp_rw [h,transpose_apply]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem original (r : Raw n χ κ D p₀) (v : μ i) :
    (U₀) *ᵥ backed κ b₀ N H a μ K i = K i := by
  funext j
  have e : i ∉ {i | ¬μ i} := fun h => h v
  rw [← entry (safe (N:=N) (H:=H) (a:=a) (b₀:=b₀) r).1 e j]
  exact congrArg (fun G : Matrix (Fin n) (Fin n) F => G i j) (r.undo (pick₀) K)

def screenAt (n : ℕ) (b : Mem Bool) (J : Ids) (X : Grid F) :=
  rectangle n J.1 fun i j => Flip.cell (n,b,X) (J.2 j) i

def castPage (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (b m₀ : Mem Bool) (X : Grid F) :=
  let J := enumerate m₀ n
  let R := trace n N H a J.1 κ D p₀ b m₀ (screenAt n b J X)
  rectangle J.1 n fun j i => R i j

def gathered (n N H a : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (b m₀ : Mem Bool) (X : Grid F) :=
  let J := enumerate m₀ n
  Flip.writeRows J.2 (castPage n N H a κ D p₀ b m₀ X) J.1

theorem encodes (r : Raw n (χ₀) κ D p₀) (v : Alt K) (w : Graded K (χ₀) Bool.not)
    (u : Match.Lined (χ₀) (backed κ b₀ N H a μ K) X) :
    Flip.Encodes (n,b₀,X) (backed κ b₀ N H a μ K) (χ₀) :=
  ⟨rfl,fun _ => rfl,u,through_alt v _ _ _,through_graded r v w _ le_rfl⟩

theorem cast_ok (r : Raw n (χ₀) κ D p₀) (v : Flip.Encodes (n,b₀,Y) K (χ₀))
    (u : Match.Lined (χ₀) (backed κ b₀ N H a μ K) X)
    (e : ∀ i : Fin n, m₀ i.val = true ↔ μ i) :
    castPage n N H a κ D p₀ b₀ m₀ X = page (Flip.build ((n,b₀,Y),m₀)) := by
  let J := enumerate m₀ n
  have s := enumerate_spec m₀ n
  have f := encodes r v.alt v.graded u
  let T := screenAt n b₀ J X
  let R := trace n N H a J.1 κ D p₀ b₀ m₀ T
  change rectangle J.1 n (fun j i => R i j) =
    rectangle J.1 n (fun j i => Flip.cell (n,b₀,Y) (J.2 j) i)
  funext j i
  by_cases z : j < J.1
  · by_cases t : i < n
    · obtain ⟨a₀,b⟩ := s.valid _ z
      let l : Fin n := ⟨J.2 j,a₀⟩
      have y : column n T j = backed κ b₀ N H a μ K l := by
        funext k
        rw [column,show T = screenAt n b₀ J X from rfl,screenAt,rectangle_in _ k.isLt z]
        exact f.read l k
      have g : column n R j = K l :=
        (trace_ok (N:=N) (H:=H) (a:=a) (b₀:=b₀) (X:=T) r e j z).trans
          (by rw [y,original r ((e l).mp b)])
      rw [rectangle_in _ z t,rectangle_in _ z t]
      exact (congrFun g ⟨i,t⟩).trans (v.read l ⟨i,t⟩).symm
    simp only [rectangle,tab_in _ _ z,tab_out _ _ (le_of_not_gt t)]
  simp only [rectangle,tab_out _ _ (le_of_not_gt z)]

theorem gathered_ok (r : Raw n (χ₀) κ D p₀) (v : Flip.Encodes (n,b₀,Y) K (χ₀))
    (u : Match.Lined (χ₀) (backed κ b₀ N H a μ K) X)
    (e : ∀ i : Fin n, m₀ i.val = true ↔ μ i) :
    gathered n N H a κ D p₀ b₀ m₀ X = gather (Flip.build ((n,b₀,Y),m₀)) := by
  unfold gathered
  rw [cast_ok r v u e]
  rfl

end NR15.Root.Thin
