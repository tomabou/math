import NR15.Root.MdThinRows
import NR15.Contact.Mask
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot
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

open NR15.Contact NR15.Root.Thin
variable {C R : Matrix (Fin n) (Fin n) F}
section
omit [NeZero n]
variable {G₀ : Set (Fin n)}

theorem mark_inside (F : Type) [Field F] (Z : List (Fin n)) :
    Forest.Inside {i | i ∈ Z} (Contact.mark F Z) := by
  intro i j h
  rw [Contact.mark,diagonal_apply] at h
  by_cases q : i = j
  · subst j
    have w : i ∈ Z := by by_contra z;simp [z] at h
    exact ⟨w,w⟩
  exact (h (ite_eq_right q)).elim

local notation "J₀" => Contact.mark F Z

theorem joint (v : Forest.Block {i | i ∉ Z} G) :
    Contact.mix (Repair.transport G A) 1 Z * G = G * Contact.mix A 1 Z ∧
    Contact.mix 1 (Repair.transport G A) Z = G * Contact.mix 1 A Z * Gᵀ := by
  have r : Disjoint {i | i ∉ Z} {i | i ∈ Z} := Set.disjoint_left.mpr (fun _ e l => e l)
  have u := mark_inside F Z
  have l := v.left u r
  have t := v.right u r
  have lt := v.tr.left u r
  have tt := v.tr.right u r
  constructor
  · rw [mix_eq,mix_eq,Repair.transport,Matrix.one_mul,
      Matrix.mul_assoc _ Gᵀ,lt,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,t,
      Matrix.mul_assoc _ (J₀),t,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,l,Matrix.mul_assoc]
  rw [mix_eq,mix_eq,Repair.transport,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc _ Gᵀ,lt,
    Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add,l,Matrix.add_mul,tt,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc G A,← Matrix.mul_assoc G A (J₀),Matrix.mul_assoc _ (J₀),tt]

theorem swap (v : Forest.Block {i | i ∉ Z} G) (e : Equations A B Z) :
    Equations (Repair.transport G A) (Repair.transport G B) Z := by
  rw [Contact.eqn] at e ⊢
  obtain ⟨r,t⟩ := joint (A:=A) v
  rw [t]
  rw [show Repair.transport G B = G * B * Gᵀ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,r,Matrix.mul_assoc G,e]

theorem flip (v : Forest.Block {i | i ∉ Z} G) (e : Equations A B Z)
    (r : Z.Nodup) (z : Alt B) (c : Flip.Encodes (n,b₀,X) (Repair.transport G A) χ)
    (w : ∀ i : Fin n, m₀ i.val = true ↔ i ∈ Z) :
    Flip.Encodes (Flip.run ((n,b₀,X),m₀)) (Repair.transport G B) (switched χ Z) := by
  have u := swap v e
  exact Flip.correct (X:=Z) ⟨c,w,r,Contact.corner_regular u⟩ (u.principal c.alt)
    (transport_alt _ z)

theorem fixed_entry (v : Forest.Block G₀ G) (h : i ∉ G₀) (q : j ∉ G₀) :
    Repair.transport G B i j = B i j := by
  rw [entry v h j,mulVec,dotProduct]
  simp_rw [v.outer (Or.inl q)]
  exact congrFun (one_mulVec (B i)) j

theorem residual (v : Forest.Block G₀ G) (e : B = C + R)
    (a : Forest.Inside G₀ᶜ R) :
    Repair.transport G B = Repair.transport G C + R := by
  have r : Disjoint G₀ G₀ᶜ := disjoint_compl_right
  rw [e,Repair.transport,Matrix.mul_add,Matrix.add_mul,v.left a r,v.tr.right a r]
  rfl

theorem prune_ok {w : Refill.Repoint.Input} {x : Flip.Board F} {h : Bool}
    (a : Flip.Encodes x C χ) (v : Alt B)
    (q : ∀ i j : Fin n, (if within w i.val j.val = h then C i j else 0) = B i j) :
    Flip.Encodes (prune w x h) B χ := by
  let g := enumerate x.2.1 x.1
  have l : Lists x.2.1 x.1 g := enumerate_spec _ _
  refine ⟨a.size,a.color,?_,v,?_⟩
  · intro i j e
    obtain ⟨k,m,b⟩ := l.all i.val (i.isLt.trans_eq a.size.symm) ((a.color i).trans e)
    change Flip.writeRows g.2 (UpperFile.entries w x h g) g.1 i.val j.val = _
    rw [← b,Flip.writes _ l.inject k m,UpperFile.entries,
      rectangle_in _ m (j.isLt.trans_eq a.size.symm),b,a.row i j e]
    exact q i j
  intro i j t
  exact a.graded i j (fun e => t (by rw [← q i j,e];simp))

theorem prune_flip {w : Refill.Repoint.Input} {x : Flip.Board F}
    (v : Forest.Block γ.hiddenᶜ G) (e : B = C + R)
    (a : Flip.Encodes x (Repair.transport G B) χ)
    (q : ∀ i j : Fin n, within w i.val j.val = true ↔ γ.internal i j)
    (c : ∀ i j, γ.internal i j → C i j = 0)
    (r : ∀ i j, R i j ≠ 0 → γ.internal i j)
    (h : ∀ i j, γ.internal i j → i ∈ γ.hidden ∧ j ∈ γ.hidden)
    (ca : Alt C) (ra : Alt R) :
    Flip.Encodes (prune w x false) (Repair.transport G C) χ ∧
    Flip.Encodes (prune w x true) R χ := by
  have t : Forest.Inside (γ.hiddenᶜ)ᶜ R := by
    rw [compl_compl]
    exact fun i j u => h i j (r i j u)
  rw [residual v e t] at a
  refine ⟨prune_ok a (transport_alt _ ca) ?_,prune_ok a ra ?_⟩ <;> intro i j
  all_goals
    rw [Matrix.add_apply]
    by_cases y : within w i.val j.val = true
    · have b := (q i j).mp y
      have z := h i j b
      have u : Repair.transport G C i j = 0 :=
        (fixed_entry v (fun p => p z.1) (fun p => p z.2)).trans (c i j b)
      simp [u,y]
    have u : R i j = 0 := Classical.byContradiction (fun b => y ((q _ _).mpr (r i j b)))
    simp [u,Bool.eq_false_iff.mpr y]

end

end NR15.Root.Pivot
