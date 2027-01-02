import NR15.Root.Economy

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable {B₁ B₂ B₃ : Finset I} {P₀ : Net.Plan} {D₁ : Stages I F}
    {j₀ : I} {Y₀ : Sequence I F}
open Matrix Module

def Forested (h : I → I) (G : Finset I) :=
  ∀ i ∈ G, h i ≠ i ∧ ∀ j ∈ G, h i = h j

theorem steady_dark (a : Forested owner G₀) (m : Path.Choice owner id B₁) :
    (Spine.dark χ B₁).card ≤ darkQuota χ G₀ + 1 := by
  let Y := Spine.dark χ B₁
  let Z := Spine.dark χ G₀
  have s : (Y ∩ Z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i g j t
    obtain ⟨q,d⟩ := mem_inter.mp g
    obtain ⟨v,u⟩ := mem_inter.mp t
    have p := a i (mem_filter.mp d).1
    have h := p.2 j (mem_filter.mp u).1
    obtain ⟨k,_,_,j'⟩ := m i (mem_filter.mp q).1
    have b := ((j' i rfl).mp (mem_filter.mp q).1).resolve_left p.1.symm
    have c := ((j' j h.symm).mp (mem_filter.mp v).1).resolve_left <|
      fun l => (a j (mem_filter.mp u).1).1 (h.symm.trans l.symm)
    exact b.trans c.symm
  have p : Y ∪ Z ⊆ Spine.dark χ univ := by
    intro i e
    rcases mem_union.mp e with y|y <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp y).2⟩
  have q := card_union_add_card_inter Y Z
  have := card_le_card p
  change Y.card ≤ (Spine.dark χ univ).card - Z.card + 1
  omega

def zeroLift (F : Type) [Field F] (S : Finset I) : (↥S → F) →ₗ[F] (I → F) :=
  { toFun := fun y j => if p : j ∈ S then y ⟨j,p⟩ else 0
    map_add' := by intros; ext j; simp; split <;> simp
    map_smul' := by intros; ext j; simp }

theorem hit_size (u : Hit K B₁ f g) (c : Graded K χ Bool.not) :
    B₁.card ≤ 2 * (Spine.dark χ B₁).card + 2 := by
  let D := Spine.dark χ B₁
  let x := zeroLift F B₁
  let test : (↥B₁ → F) →ₗ[F] F × F × (↥D → F) × (↥D → F) :=
    { toFun := fun y => (f ⬝ᵥ (x y),g ⬝ᵥ (x y),fun i => x y i.val,fun i => (K *ᵥ x y) i.val)
      map_add' := by intros; ext <;> simp [mulVec_add,dotProduct_add]
      map_smul' := by intros; ext <;> simp [mulVec_smul,dotProduct_smul] }
  have p : Function.Injective test := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro y h
    change test y = 0 at h
    simp only [test,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_eq_zero] at h
    obtain ⟨a,b,d,z⟩ := h
    have m : Schur.On B₁ (x y) := by
      intro i q
      simp [x,zeroLift,q]
    have v : x y = 0 := by
      apply u _ ⟨m,?_⟩ a b
      intro i e
      cases t : χ i with
      | false =>
        apply sum_eq_zero
        intro j _
        by_cases r : K i j = 0
        · exact mul_eq_zero_of_left r _
        by_cases l : j ∈ B₁
        · have q := c i j r
          rw [t] at q
          exact mul_eq_zero_of_right _ (congrFun d ⟨j,mem_filter.mpr ⟨l,q⟩⟩)
        rw [m _ l,mul_zero]
      | true => exact congrFun z ⟨i,mem_filter.mpr ⟨e,t⟩⟩
    exact show y = 0 from funext fun i => by
      simpa [x,zeroLift,i.property] using congrFun v i.val
  have q := LinearMap.finrank_le_finrank_of_injective p
  simp only [finrank_prod,finrank_pi,Fintype.card_coe,finrank_self] at q
  unfold D at q
  omega

end NR15.Root.Loom
