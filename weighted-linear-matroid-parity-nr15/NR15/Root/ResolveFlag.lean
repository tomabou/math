import NR15.Root.SectionGroup

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

open DNS.Spine DNS Hubs
variable {s₀ : Stars K h} {E : (hubs s₀ c).Resolution} {k l : Hub h}

theorem Filled.scale (a : Filled K h S c) (m : r ≠ 0) : Filled K h S (r • c) := by
  intro g z x y
  have u := y.2
  rw [smul_dotProduct,smul_eq_mul] at u
  refine a g ?_ x ⟨y.1,(mul_eq_zero.mp u).resolve_left m⟩
  intro X d b
  apply z _ d
  intro p w q v
  rw [smul_dotProduct,smul_eq_mul] at q
  exact b p w ((mul_eq_zero.mp q).resolve_left m) v

theorem local_full (n : E.full k) :
    Filled K h (Path.scope E k) (E.row k) := by
  classical
  intro g t x y
  have w := (E.inside n x).mpr ⟨fun i e => y.1 _ (mt Path.mem_scope.mp e),y.2⟩
  apply w
  intro D m z
  obtain ⟨u,v⟩ := port_legal (c:=E.row k) (g:=g) (z₀:=D) s₀ z
  refine t _ ⟨?_,u.2⟩ v
  intro j a
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp a
  change (hubs s₀ c).port D (i,b) ∈ Path.scope E k
  rw [Path.mem_scope,Path.owner]
  exact (mem_filter.mp (m i.property)).2

theorem local_unit (n : ¬ E.full k) : UnitStar h k.val (Path.scope E k) := by
  refine ⟨k.property,fun j => Path.mem_scope.trans ⟨fun a => ?_,fun a => ?_⟩⟩
  · exact congrArg Subtype.val (E.singleton a n).symm
  have : (hubs s₀ c).ofAxis j = k := Subtype.ext a
  rw [this]
  exact E.eqv.refl _

def piece (E : (hubs s₀ c).Resolution) (k : Hub h) (pin : I) : Section I F := by
  classical
  exact if E.full k then .first (Path.scope E k) pin ((E.row k pin)⁻¹ • E.row k)
    else .second (Path.scope E k) k.val

@[simp] theorem piece_axes (E : (hubs s₀ c).Resolution) (k : Hub h) (i : I) :
    (piece E k i).axes = Path.scope E k := by
  unfold piece
  split <;> rfl

theorem piece_cert (p : E.full k → E.row k i ≠ 0) : (piece E k i).Cert K h := by
  classical
  unfold piece
  split
  next b =>
    have m := p b
    have w : i ∈ Path.scope E k := Path.mem_scope.mpr (E.atom m)
    refine ⟨?_,⟨on_axis w,?_⟩,(local_full b).scale (inv_ne_zero m)⟩
    · intro a y j u
      rw [Path.mem_scope,show (hubs s₀ c).ofAxis j = (hubs s₀ c).ofAxis a from
        Subtype.ext u]
      exact Path.mem_scope.mp y
    rw [dot_axis,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ m]
  next b => exact local_unit b

theorem piece_space (p : E.full k → E.row k i ≠ 0)
    (y : x ∈ (piece E k i).W) : Path.space E k x := by
  classical
  unfold piece at y
  unfold Path.space
  split
  next e =>
    rw [ite_eq_left e] at y
    have z := y.2
    rw [smul_dotProduct,smul_eq_mul] at z
    exact ⟨y.1,(mul_eq_zero.mp z).resolve_left (inv_ne_zero (p e))⟩
  next e =>
    rw [ite_eq_right e] at y
    obtain rfl : x = axis F k.val := y
    exact Path.lone_axis _

end NR15.Root.Flag
