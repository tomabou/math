import NR15.Root.TendEvaluate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tend
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

open Display Carrier
variable {Z A A₁ W : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    {D₀ : Port.Factors F} {r : ℕ → ℕ} {o : I → ℕ} {L : Mem Bool} {f₀ f₁ : Mem ℕ}
    {c₀ c₁ : Cargo.Canvas F} {s s₁ s₂ : Stack} {m l p q p₁ q₁ X₀ r₀ N : ℕ}
    {E : Gate.Board} {b b' : Cards F} {ε : ℝ} {δ : 0 < ε}
    {ℒ : Grid F} {z₀ : Carrier.Notes F} {desk : Cargo.Desk F}
    {permit : ℕ → Finset I → Prop} {J₁ : Job F (TF.Request F) (Loom.Package F)}

variable (u : Cargo.Open B k ρ o χ W T N permit ε X₀ r₀ desk) (g : T ⊆ W)
    (w : Passage K B h k ρ d S U T Z R V e t P)
    (mv : Moved K t R V P e v)
    (sol : Ledger.Solved o K A P V v ℒ)
    (p₀ : T ⊆ A) (color : Graded K χ Bool.not)
    (pal : Palette o S T h k f₀ desk.2.2.1 L)
    (tag₀ : Labels o χ m e H r E b)
    (sel : P ⊆ H)
local notation "route" => (desk,(f₀,L),b,ℒ)
local notation "piece" => reserve k T e j
local notation "origin" => Role.area (e j)
local notation "jet" => K *ᵥ v j
local notation "sum" => bid (Prod.snd (Prod.fst desk)) X₀ χ (piece)
local notation "slots" => Hall.change P V e

local notation "fee" => baseCost (Prod.snd (Prod.fst desk)) X₀ h χ e j

def queue (b : Cards F) (s : Stack) := Spine.picked s (fun i => decide (kind b i = 1))
theorem quick_queue :
    Quick F (fun x : Cards F × Stack => x.2.1) (fun x => queue x.1 x.2) :=
  Stack.paid_take _ Fixed.right
    (show Fixed F (fun y : (Cards F × Stack) × ℕ =>
      decide (kind y.1.1 y.2 = 1)) by circuit) (Quick.unit _) (fun _ => le_add_of_nonneg_right zero_le_one)

include w tag₀ sel
theorem queued (pick : Stack.Lists s P) :
    Stack.Lists (queue b s) (slots) := by
  have eq : slots = P.filter (fun i => decide (kind b i = 1) = true) := by
    ext i
    rw [mem_change,mem_inter,mem_filter,decide_eq_true_eq]
    by_cases g : i ∈ P
    · rw [tag₀.flag (sel g)]
      have d : (e i).tier = true → i ∈ V := by
        intro t
        by_contra n
        obtain ⟨y,_,a⟩ := w.source _ (mem_sdiff.mpr ⟨w.best.sub g,n⟩)
        rw [a] at t;cases t
      tauto
    tauto
  rw [eq]
  exact Chain.take_lists pick _

include u g mv sol p₀ color pal

def Scripts (δ : 0 < ε) (o : I → ℕ) (h : I → I) (χ : I → Bool)
    (e : ℕ → Role I F) (V P : Finset ℕ) (Y : ℕ → Finset I)
    (X : ℕ) (r : Brief F) :=
  ∀ j ∈ Hall.change P V e, ∃ s', (scan F δ).Runs (r,j) s'
    (baseCost r.1.1.2 X h χ e j +1) ∧ Vault.Pointed o (Y j) s'

theorem bundle (δ : 0 < ε) :
    ∃ Y₀, Casts B k (slots) (reserve k T e) (fun i => K *ᵥ v i) Y₀ ∧
      Scripts δ o h χ e V P Y₀ X₀ route := by
  classical
  have x (j : ℕ) : ∃ Z, j ∈ slots → ∃ s', (scan F δ).Runs (route,j) s'
      (baseCost desk.1.2 X₀ h χ e j+1) ∧ Vault.Pointed o Z s' ∧ ∃ L₀,
      Flag.Reached B k (reserve k T e j) (K *ᵥ v j) (reserve k T e j) L₀ Z := by
    by_cases d : j ∈ slots
    · obtain ⟨Z,r⟩ := evaluated u g w mv sol p₀ color pal tag₀ sel δ d
      exact ⟨Z,fun _ => r⟩
    exact ⟨∅,fun h => (d h).elim⟩
  choose Y₀ y using x
  exact ⟨Y₀,⟨fun i d => (y i d).choose_spec.2.2⟩,
    fun i d => ⟨_,(y i d).choose_spec.1,(y i d).choose_spec.2.1⟩⟩

end NR15.Root.Tend
