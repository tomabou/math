import NR15.Root.Few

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

theorem attest {t : Note I F} (b : LinearIndependent F (emitted (W ++ t :: Y₀))) :
    ∃ g, Lost g W ∧ g ⬝ᵥ t.1 ≠ 0 := by
  let i : Fin (W ++ t :: Y₀).length := ⟨W.length,by simp⟩
  obtain ⟨φ,m,z⟩ := NR15.Flag.Ordered.outside ((linearIndependent_iff_notMem_span.mp b) i)
  let g := (dotProductEquiv F I).symm φ
  have pr (x) : g ⬝ᵥ x = φ x := by
    rw [← dotProductEquiv_apply_apply]
    simp [g]
  refine ⟨g,fun v h => ?_,?_⟩
  · obtain ⟨j,n,rfl⟩ := List.mem_iff_getElem.mp h
    let k : Fin (W ++ t :: Y₀).length := ⟨j,by simp;omega⟩
    rw [pr]
    apply z
    exact Submodule.subset_span ⟨k,⟨Set.mem_univ _,(show k ≠ i from fun q => n.ne (congrArg Fin.val q))⟩,
      by simp [emitted,List.get_eq_getElem,k,List.getElem_append_left n]⟩
  rw [pr]
  simpa [emitted,i,List.get_eq_getElem] using m

theorem realizes {t : Note I F} (a : Normal K owner B₁ f ρ W)
    (b : LinearIndependent F (emitted W)) (m : t ∈ W) :
    Live owner B₁ t.2 ∧ ∃ g, Hit K t.2 f g := by
  obtain ⟨A,M,rfl⟩ := List.append_of_mem m
  obtain ⟨g,w,q⟩ := attest b
  have s := (show Ordered _ _ _ _ from a).found _ _ _ rfl _ w q
  exact ⟨s.hit.1,g,s.hit.2⟩

theorem hit_width {t : Note I F} (a : Normal K owner B₁ f ρ W)
    (b : LinearIndependent F (emitted W)) (m : t ∈ W)
    (o : Forested owner G₀) (z : Graded K χ Bool.not) :
    t.2.card ≤ 2*darkQuota χ G₀ + 4 := by
  obtain ⟨l,g,u⟩ := realizes a b m
  have y := hit_size u z
  have q := steady_dark (χ:=χ) o l.2.1
  omega

theorem award_token (a : LinearIndependent F (emitted (Sheet.sequence x y v η L))) (m : e ∈ L) :
    ∃ g, award (assigned x y v g) L = some e.2 := by
  obtain ⟨A,M,rfl⟩ := List.append_of_mem m
  rw [sequence_merge] at a
  change LinearIndependent F (emitted (Sheet.sequence x y v η A ++
    (route (compute x y v) e.1,Net.support η e.2) :: Sheet.sequence x y v η M)) at a
  obtain ⟨g,w,q⟩ := attest a
  refine ⟨g,?_⟩
  have u : award (assigned x y v g) A = none := by
    have t := (predicted x y v g η A).symm.trans (predict_none w)
    simpa using t
  rw [award_right u,award_step,assigned_one,ite_eq_right q]

end NR15.Root.Loom
