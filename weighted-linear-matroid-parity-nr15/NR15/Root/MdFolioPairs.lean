import NR15.Root.MdFolioSeed
import NR15.Root.MdFolioFire
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

def Unions (task : Reprice.Task (Ordinary.Name p S₀) n) (L : Set (Fin n)) :=
  ∀ i ∈ L, ∀ j, task.name i = task.name j → j ∈ L

theorem paired_names {β : Spin.Structure (Fin n)}
    (h : β.Pairs (mates (Branched.layout task))) : Unions task β.zone := by
  induction β with
  | void =>
    intro i g
    exact g.elim
  | pair i j =>
    obtain ⟨u,b,rfl,rfl⟩ := h
    intro i x m e
    obtain rfl|rfl := x
    · obtain ⟨⟨q,r⟩,rfl⟩ := task.place.surjective m
      simp only [Branched.layout,Reprice.Task.name,Equiv.symm_apply_apply] at e
      subst q
      cases r <;> cases b
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl rfl
    obtain ⟨⟨q,r⟩,rfl⟩ := task.place.surjective m
    simp only [Branched.layout,Reprice.Task.name,Equiv.symm_apply_apply] at e
    subst q
    cases r <;> cases b
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl rfl
  | merge _ _ left right =>
    intro i z j e
    exact (show _ ∨ _ from z).imp (fun k => left h.1 _ k _ e) (fun k => right h.2 _ k _ e)
  | stretchBy _ _ f => exact f h

theorem Unions.outside (v : Unions task c.zone) :
    Outside c.zone (fun _ => false) (Solo.address c r₁ task) := by
  have hd (i) (h : i ∉ c.zone) : Solo.address c r₁ task i = task.snd (task.name i) := ite_eq_right h
  have away (i) (h : i ∉ c.zone) (j) (e : task.name i = task.name j) : j ∉ c.zone :=
    fun m => h (v _ m _ e.symm)
  have outside (i) (h : i ∉ c.zone) : Solo.address c r₁ task i ∉ c.zone := by
    rw [hd i h]
    exact away i h _ (task.right _).symm
  refine ⟨outside,?_,?_,by simp⟩
  · intro i h
    rw [hd _ (outside i h),hd i h,task.right]
  intro j h m
  have a : task.snd (task.name j) = j := (hd _ h).symm.trans m
  have p := away j h _ (task.left _).symm
  refine ⟨_,p,?_,?_,?_⟩
  · rw [hd _ p,task.left,a]
  · exact (task.diff _).trans_eq a
  intro k h v
  rw [hd _ h,← a] at v
  exact (task.pairs k (show task.name k = task.name j by simpa using congrArg task.name v)).symm.imp
    (fun g => g.trans a) id

theorem Unions.labels (v : Unions task c.zone) (b : Upper.Build true c ρ π τ χ Q A₀)
    (lbl : Refill.Labels r₁ ρ c) : Refill.Labels (Solo.address c r₁ task) ρ c := by
  refine (upper_part lbl).2 _ (fun _ h => ite_eq_left h) ?_
  intro i h j eq
  by_contra hz
  exact (v.outside (r₁:=r₁)).closed j hz
    ((eq.symm.trans (show Solo.address c r₁ task i = r₁ i from ite_eq_left h)).symm ▸
      lbl.inside b h)

theorem Stowed.tag (v : Stowed f N H a b M)
    (live : ∀ i : Fin n, active i.val = true ↔ i ∈ f.shape.zone)
    (coded : ∀ i : Fin n, flags i.val = (task.snd (task.name i)).val) :
    ∀ i : Fin n, Solo.ids f.z active flags i.val = (Solo.address f.shape f.root task i).val := by
  intro i
  rw [Solo.ids,tab_in _ _ (i.isLt.trans_eq v.ok.width.symm)]
  by_cases h : i ∈ f.shape.zone
  · rw [ite_eq_left ((live i).mpr h),v.ok.names,Solo.address,ite_eq_left h]
  rw [ite_eq_right (mt (live i).mp h),coded,Solo.address,ite_eq_right h]

end NR15.Root.Cargo
