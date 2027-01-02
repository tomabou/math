import NR15.Root.FieldPrepared

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fieldwork
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q R X Y Z : Finset I}
    {h k : I → I} {ρ : I → ℕ} {i j l : I}
    {x y f g : I → F}

variable {D E : Finset T} {b : Section T F} {c : Section I F}
    {L : List (Section T F)} {n : ℕ}
variable {χ : I → Bool} {d u : Bool}
open Hubs
open Flag.M1
variable {e : I → ℕ} {v : Seed F} {l₀ : Stack} {D₀ : Mem F} {A : Inventory F} {q : Mem ℕ}
    {p : I → ℤ} {k₀ : ℕ}

def simple (v : Seed F) (D₀ : Mem F) (q : Mem ℕ) (a : ℕ) :=
  TF.request v D₀ q (fun _ => 0) a false 0

variable (w : Prepared K h T e χ v)
include w

theorem Prepared.flag (m : MonoRow χ d (Hollow.trim T f)) (p : ∀ i ∈ T, D₀ (e i) = f i)
    (a : ∀ i ∈ T, q (e i) = ρ i) (b : ∀ i ∈ T, e i < k₀) (u : Ranked h ρ)
    (l : Filled K h T f) (z : End T f x) :
    TF.Valid (within T (mask K h)) (owner w.all w.idem) (cut T f) (here T ρ) ∅
      (here T e) (here T χ) (fun _ => 0) (simple v D₀ q k₀) := by
  refine ⟨w.stored,w.stars,fun i => p _ i.property,fun i => a _ i.property,fun _ => rfl,
    fun i => b _ i.property,rfl,(grade_mask w.grade).sub _,no_price,⟨d,?_⟩,
    ⟨0,fun _ _ => rfl⟩,fun i => u i.val,w.full l z,?_⟩
  · intro i n
    exact m i.val (by rw [Hollow.trim_in i.property]; exact n)
  exact ⟨cut T x,fun _ y => False.elim (y (mem_univ _)),(dot_cut z.on f).symm.trans z.norm⟩

theorem Prepared.serve {j : NR15.Root.Index.Job F (TF.Request F) (Loom.Package F)} (r : TF.Sound F j)
    (m : MonoRow χ d (Hollow.trim T f)) (p : ∀ i ∈ T, D₀ (e i) = f i)
    (a : ∀ i ∈ T, q (e i) = ρ i) (b : ∀ i ∈ T, e i < k₀) (u : Ranked h ρ)
    (l : Filled K h T f) (z : End T f x) (nz : T.card ≤ n) :
    ∃ s W q₀, j.Runs (simple v D₀ q k₀) s (TF.fee ∅ (here T χ) n) ∧
      TF.Reply (within T (mask K h)) (owner w.all w.idem) (cut T f) (here T ρ) ∅
        (here T e) (here T χ) (fun _ => 0) k₀ W q₀ s (TF.scale n) ∧
      Normal K h T f ρ (W.map liftNote) := by
  obtain ⟨s,W,q₀,v,h⟩ := r (w.flag m p a b u l z) ((Fintype.card_coe T).le.trans nz)
  exact ⟨s,W,q₀,v,h,w.normal h.valid.normal⟩

end NR15.Root.Fieldwork
