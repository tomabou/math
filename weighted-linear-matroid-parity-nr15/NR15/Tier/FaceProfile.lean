import NR15.Tier.PageTicket
/-! Certification of the actual input to the sparse evaluator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 Sum Finset Sparse SignedTerminal NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F}
  {Z : Chart.Form F (pairs x)} {y : Output}
  {T : Selection (pairs x) → Option (Axis x) → F}

abbrev pack (x : Hand F) (y : Output) := Builder.evaluated (scene x) y.1 (records x y) (indices x)
abbrev colors (x : Hand F) (y : Output) := Builder.palette (scene x) (indices x) y.1 (records x y)
abbrev tags (x : Hand F) (y : Output) := Builder.labels (scene x) y.1 (records x y)
abbrev family (x : Hand F) (Z : Chart.Form F (pairs x)) :=
  Builder.family (x:=scene x) (square x Z) (probeAt x) (face x).symm
abbrev wanted (x : Hand F) (Z : Chart.Form F (pairs x)) :=
  Builder.wanted (x:=scene x) (square x Z) (probeAt x) (face x).symm

structure Profile (x : Hand F) (Z : Chart.Form F (pairs x)) (y : Output) : Prop where
  pos : Positive x Z
  aligned : Aligned x Z
  ordered : ∃ k : Builder.Labels (scene x) → ℤ, Exterior.Price k ∧
    ∀ i, tags x y i ∈ greedy F (family x Z) k

theorem Positive.profile {σ : ℝ} (p : Positive x Z) (s : Passes F σ)
    (o : (p.test s).Correct y) (b : Aligned x Z)
    (l : ∀ V, Response F (check x Z (column x) V) (T V)) : Profile x Z y := by
  obtain ⟨k,d,_,e⟩ := p.selected_profiles s o l
  have c (V : Selection (pairs x)) :
      Response F (Builder.originalCheck (x:=scene x) (square x Z) (probeAt x) (face x).symm V)
        (T V) := (p.odd_eq V).symm ▸ l V
  obtain ⟨w,h,m⟩ := Builder.ticket_greedy (x:=scene x) p.one_tone
    (face x).symm.injective c d
  refine ⟨p,b,w,h,?_⟩
  intro i
  rw [tags,record_ticket]
  exact m _ (show labels (pairs x) y i ∈ greedy F T k by rw [← e];exact Set.mem_range_self _)

namespace Profile
variable (a : Profile x Z y)
include a

theorem bound : 0 < Builder.limit (scene x) :=
  a.pos.pos.trans_le (Nat.le_add_right _ _)

theorem valid : Builder.GreedySet (scene x) y.1 (records x y) :=
  ⟨Pale x,inferInstance,inferInstance,square x Z,probeAt x,(face x).symm,_,
    a.aligned.represents,a.ordered.choose_spec⟩

theorem short (i : Fin y.1) : (records x y i.val).1 ≤ Builder.width (scene x) := by
  rw [record_length,Builder.width]
  have nz : family x Z (tags x y i) ≠ 0 :=
    fun b => a.ordered.choose_spec.2 i (b.symm ▸ Submodule.zero_mem _)
  have e := Builder.family_size (Builder.labels (scene x) y.1 (records x y) i) nz
  omega

theorem shape : let z := colors x y
    Trim.Shape y.1 (pack x y) z.2.1 z.2.2 (Builder.placeNo (x:=scene x) (W:=Pale x) (address x)) z.1 :=
  Builder.shaped a.aligned.represents (numbered x) (stars x) a.ordered.choose_spec.2 a.pos.pos

theorem realize (l : ∀ V, Response F (check x Z (column x) V) (T V)) (i : Fin y.1) :
    ∃ c : F, c ≠ 0 ∧ ∀ j : Axis x, pack x y i.val ((number x j).val+1) =
      c * T (labels (pairs x) y i) (some j) := by
  obtain ⟨u,v,e⟩ := Builder.evaluated_realized a.aligned.represents (numbered x)
    a.ordered.choose_spec.2 a.bound i
  have m (V : Selection (pairs x)) :
      Response F (Builder.originalCheck (x:=scene x) (square x Z) (probeAt x) (face x).symm V)
        (T V) := (a.pos.odd_eq V).symm ▸ l V
  obtain ⟨b,n,r⟩ := Builder.ticket_ratio (x:=scene x) a.pos.one_tone
    (face x).symm.injective (m (labels (pairs x) y i))
  refine ⟨u*b,mul_ne_zero v n,?_⟩
  intro j
  have w := congrFun e ((face x).symm j)
  change pack x y i.val (address x ((face x).symm j)+1) =
    u * wanted x Z (Builder.labels (scene x) y.1 (records x y) i) ((face x).symm j) at w
  rw [address_back,record_ticket] at w
  rw [w,mul_assoc]
  exact congrArg (fun v => u*v) (congrFun r (some j))

end Profile
end NR15.Tier.Deal
