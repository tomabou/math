import NR15.Root.LedgerPrint

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


open Hall Vault
variable {id : I → ℕ} {α₀ : Mem ℕ} {s q : Stack} {z₀ : Vault.Product F}
    {d₁ : Mem F} {φ : Fin s.1 ≃ ↥Q} {n n₀ n₁ : ℕ}
variable {u₁ : Sheet F} {D₂ : ℕ → Finset I} {f₁ : ℕ → I → F}

variable {book : Mem (Ink F)}

variable (a₀ : Ok K h ρ T U R V e t P)
    (y₀ : Stack.Lists q P)
    (d : ∀ j ∈ P, Patch id (chosen e j) (weight e j) (book j) n)
    (g : Set.InjOn id S) (r₁ : mass e t P ⊆ S)
include a₀ y₀ d g r₁

omit a₀ y₀ d g r₁ in
def marked (n : ℕ) (u : Sheet F) (l r : ℕ) :=
  tab false n fun i => decide (u.1 i ≠ 0) || decide (i = l) || decide (i = r)

theorem marked_ok (p : Scope id S n₀) (v : l ∈ S) :
    marked n₀ (posted n q book) (id (t true)) (id (t false)) (id l) = true ↔
      l ∈ mass e t P := by
  have z : (posted n q book).1 (id l) ≠ 0 ↔ ∃ j ∈ P, l ∈ chosen e j := by
    refine ⟨?_,fun ⟨j,b,y⟩ => by rw [assigned a₀ y₀ d g r₁ b y]; simp⟩
    intro x
    by_contra! y
    exact x (absent y₀ d g r₁ v y)
  have e₁ (α : Bool) : id l = id (t α) ↔ t α = l :=
    ⟨fun y => (g v (r₁ (Bay.mem_aux t α)) y).symm,fun y => by rw [y]⟩
  rw [marked,tab_in _ _ (p _ v),Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq,z,e₁,e₁,Hall.mass,Bay.mem_whole]
  simp only [Bool.exists_bool,or_assoc]
  exact or_congr Iff.rfl or_comm

omit d g r₁ in
theorem scale (n : ℕ) :
    (q.1+1)*n ≤ ((mass e t P).card+1)*n := by
  apply Nat.mul_le_mul_right
  rw [y₀.2]
  apply Nat.succ_le_succ
  have u := a₀.program
  have z := a₀.selection
  have h : ∀ i : ↥P, ∃ j, j ∈ chosen e i.val := by
    intro i
    by_cases m : i.val ∈ V
    · exact (a₀.picked.live _ (mem_inter.mpr ⟨i.property,m⟩)).2.2
    have d := mem_sdiff.mpr ⟨i.property,m⟩
    rw [z.source _ d,u.source _ d]
    exact ⟨_,mem_singleton_self _⟩
  choose f v using h
  have y : Function.Injective f := by
    intro i j t
    by_contra n
    exact disjoint_left.mp (u.dis _ i.property _ j.property (fun m => n (Subtype.ext m)))
      (z.sub _ i.property (v i)) (z.sub _ j.property (t.symm ▸ v j))
  have w : Function.Injective (fun i : ↥P =>
       (⟨f i,Bay.sub_whole i.property (v i)⟩ : ↥(mass e t P))) :=
    fun i j p => y (congrArg Subtype.val p)
  simpa using Fintype.card_le_of_injective _ w

end NR15.Root.Ledger
