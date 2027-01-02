import NR15.Tier.OAServe
/-! Select one live non-hub at maximum local rank, if any. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ t : ℝ} {a : Input F} {z : State} {u : Label F} {γ : Service F}

def eligible (x : Step F) (j : ℕ) : Bool :=
  if j = x.1.2.2.2.1 then false else (x.2.2 j).1
def findArm (x : Step F) :=
  seek x.1.2.1.2 (eligible x) x.1.1.1.2.1 x.1.2.1.1

theorem arm_lookup (p : Valid K h e χ f ρ a) (v : Spells e (.second S i) u)
    (o : PointsAll e h z.2 P) (j : I) :
    eligible ((env a,u),z) (e j) = true ↔ j ≠ i ∧ P j ≠ none := by
  simp [eligible,v.2.2,p.actual.inj.eq_iff,(o j).enabled]

theorem arms_list (p : Valid K h e χ f ρ a) (v : Spells e (.second S i) u)
    (o : PointsAll e h z.2 P) :
    Leads {k | ∃ j ∈ S, e j = k ∧ j ≠ i ∧ P j ≠ none} a.2.1
      (findArm ((env a,u),z)) := by
  let g := eligible ((env a,u),z)
  have q : {k | ∃ j ∈ S, e j = k ∧ j ≠ i ∧ P j ≠ none} =
      {k | ∃ j < u.1.1, u.1.2 j = k ∧ g k = true} := by
    ext k
    constructor
    · rintro ⟨j,m,rfl,n,x⟩
      obtain ⟨l,a,b⟩ := v.1.exists (mem_image_of_mem e m)
      exact ⟨l,a,b,(arm_lookup p v o _).mpr ⟨n,x⟩⟩
    rintro ⟨l,r,rfl,q⟩
    obtain ⟨j,m,d⟩ := mem_image.mp (v.1.get r)
    exact ⟨j,m,d,(arm_lookup p v o _).mp (d.symm ▸ q)⟩
  rw [q]
  exact scan_leads _ _ _ _

theorem pick_ok (p : Valid K h e χ f ρ a) (v : Spells e (.second S i) u)
    (o : PointsAll e h z.2 P) :
    let b := findArm ((env a,u),z)
    (b.1 = false ∧ Pick S ρ i P none) ∨
      b.1 = true ∧ ∃ j Y, e j = b.2 ∧ Pick S ρ i P (some (j,Y)) := by
  let b := findArm ((env a,u),z)
  have d := arms_list p v o
  have l (k) (a : k ∈ S) (m : k ≠ i) (n : P k ≠ none) :=
    d.2 (e k) ⟨k,a,rfl,m,n⟩
  by_cases y : b.1 = true
  · obtain ⟨j,m,z₀,w,n⟩ := d.1 y
    obtain ⟨Y,v₀⟩ := Option.ne_none_iff_exists'.mp n
    refine .inr ⟨y,j,Y,z₀,m,w,v₀,?_⟩
    intro k t o e₀
    rw [← p.order,← p.order,z₀]
    exact (l k t o e₀).2
  refine .inl ⟨by simpa using y,?_⟩
  intro k t o
  by_contra e₀
  exact y (l k t o e₀).1

end NR15.Tier.OA
