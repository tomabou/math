import NR15.Root.MdGhost
import NR15.Root.MdAllowance
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Compact NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {p : Index} {χ : Fin n → Bool}
  {u₀ : Mem Bool} {κ' : Replace.Packet F}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


def marks (n : ℕ) (p : Index) (m : Mem Bool) := tab false n fun i => m (entry p i)

structure Calm (n N H M Q : ℕ) [NeZero n] (b : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (μ : Fin n → Prop) (m : Mem Bool) : Prop where
  dark : Compact.Size b n ≤ H*H
  tall : D.1 ≤ H*H
  cols : n ≤ N
  count : D.1 ≤ N
  length : κ.1 ≤ N
  active : 0 < M
  short : M ≤ H
  depth : Hull.HeightBound κ D μ M
  strip : Splice.Sound n (κ,D,p₀)
  bits : ∀ i : Fin n, m i.val = true ↔ μ i
  addr : ∀ k < κ.1, (κ.2.1.2 k).1 = (Old.pin n κ k).val
  witness : ∃ α π v T B Z, ∃ W : ℕ,
    Kept (orderTag n κ).Known true 0 α π v (Branched.signs (fun i => b i.val)) T B ∧
    κ.1 = α.nodes ∧ (∀ i : Fin n, μ i → i ∈ Z) ∧
    Limited (orderTag n κ) α Z (W:ℤ) ∧ M*(W:ℕ) ≤ H*Q

def Valid (n N H M Q : ℕ) (b : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (m : Mem Bool) : Prop :=
  ∃ (_ : NeZero n) (μ : Fin n → Prop), Calm n N H M Q b κ D p₀ μ m

variable {b₀ : Mem Bool} {e : Bool} {V : Grid F}

namespace Correct
variable (h : Correct n p)
include h
local notation "μ₀" => convert n p κ
local notation "ρ" => h.renumber

theorem marked_eq (a : ∀ k < κ.1, (κ.2.1.2 k).1 = (tip k).val)
    (μ : Fin n → Prop) (k : ℕ) (v : k ≤ κ.1) :
    Reel.marked (μ₀) (μ ∘ ρ) 0 k = (Reel.marked κ μ 0 k).submatrix (ρ) (ρ) := by
  simp only [Reel.marked,Nat.zero_add]
  induction k with
  | zero =>
    ext i j
    simp [one_apply]
  | succ k ih =>
    have u : k < κ.1 := v
    by_cases w : Reel.flagged κ μ k
    · rw [taken ((h.flagged u).mpr w),taken w,ih u.le,h.step_eq u (a k u),submatrix_mul_equiv]
    rw [skipped (mt (h.flagged (κ:=κ) (μ:=μ) u).mp w),skipped w,ih u.le]

theorem charged_eq (a : ∀ k < κ.1, (κ.2.1.2 k).1 = (tip k).val)
    (μ : Fin n → Prop) (e : Bool) (K : Matrix (Fin n) (Fin n) F) :
    Repair.transport (drive e (Shoal.charged (μ₀) (μ ∘ ρ))) (K.submatrix (ρ) (ρ)) =
      (Repair.transport (drive e (Shoal.charged κ μ)) K).submatrix (ρ) (ρ) := by
  have z : drive e (Shoal.charged (μ₀) (μ ∘ ρ)) =
      (drive e (Shoal.charged κ μ)).submatrix (ρ) (ρ) := by
    have q : (μ₀).1 = κ.1 := rfl
    rw [Shoal.charged,Shoal.charged,q,h.marked_eq a μ _ le_rfl]
    cases e <;> simp [drive]
  rw [z,Repair.transport,Repair.transport,submatrix_mul_equiv,transpose_submatrix,
    submatrix_mul_equiv]

end Correct

local notation "d₀" => Compact.count (Prod.fst (index n b₀))
local notation "φ" => convert n (index n b₀) κ
local notation "ζ" => addresses n (index n b₀) p₀
local notation "mask₀" => marks n (index n b₀) m
local notation "ρ₀" => Correct.renumber (sorted n b₀)

namespace Calm
variable (h : Calm n N H M Q b₀ κ D p₀ μ m)
include h

theorem given :
    ∃ W, Hull.Given n (d₀) N H W (φ) D (ζ) (μ ∘ ρ₀) (mask₀) ∧ M*W ≤ H*Q := by
  have y := sorted n b₀
  obtain ⟨α,π,p,T,B,Z,W,k,r,v,a,w⟩ := h.witness
  let χ := fun i : Fin n => b₀ i.val
  have odd : ∀ i, Branched.signs χ i % 2 = 1 := by
    intro i
    cases q : χ i <;> simp [Branched.signs,q]
  obtain ⟨α',T',B',r',k',_⟩ := Crop.restrict_forest y.slots k
    (fun i _ => (ρ₀).surjective i) odd
  have x := y.depth h.strip h.depth
  refine ⟨W,⟨⟨h.active.trans_le h.short,y.dark.bound,y.dark.size.trans_le h.dark,
    h.tall,h.cols,h.count,h.length⟩,y.fit h.strip,?_,?_,
    α',_,_,_,T',B',Z.map (ρ₀).symm,k',r.trans r'.nodes.symm,?_,?_,y.limited r' a⟩,w⟩
  · intro i
    rw [marks,tab_in _ _ i.isLt,y.numbered,h.bits]
    rfl
  · exact fun i => (x i).trans h.short
  · intro i _
    change Branched.signs χ (ρ₀ i) = _
    have c : χ (ρ₀ i) = rowBits n (d₀) i := y.colors i
    rw [Branched.signs,Branched.signs,c]
  intro i s
  exact List.mem_map.mpr ⟨ρ₀ i,v _ s,Equiv.symm_apply_apply _ _⟩

theorem permit :
    Allowance.Permit n (d₀) N H M Q (φ) D (ζ) (mask₀) := by
  obtain ⟨W,g,w⟩ := h.given
  exact ⟨inferInstance,_,_,g,h.active,h.short,(sorted n b₀).depth h.strip h.depth,w⟩

end Calm

omit [NeZero n] in
theorem Valid.permit (v : Valid n N H M Q b₀ κ D p₀ m) :
    Allowance.Permit n (d₀) N H M Q (φ) D (ζ) (mask₀) := by
  obtain ⟨s,μ,h⟩ := v
  exact h.permit

def guided (n H : ℕ) (b₀ : Mem Bool) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (V : Grid F) :=
  let p := index n b₀
  unspool n p (Hull.response n (Compact.count p.1) H (convert n p κ)
    D (addresses n p p₀) (marks n p m) e (spool n p V))

theorem Calm.moved (h : Calm n N H M Q b₀ κ D p₀ μ m)
    (v : Lined (fun i => b₀ i.val) K V) :
    Lined (fun i => b₀ i.val) (Repair.transport (drive e (Shoal.charged κ μ)) K)
      (guided n H b₀ κ D p₀ m e V) := by
  have z := sorted n b₀
  obtain ⟨W,g,_⟩ := h.given
  have w := g.apply e (z.spooled (fun _ => rfl) v)
  rw [z.charged_eq h.addr] at w
  exact z.unspooled (fun _ => rfl) w

end NR15.Root.Match
