import NR15.Root.TFService
import NR15.Root.Transit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I O J : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b c p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

/-- Contact notation for physical rows. -/
def link (K : Matrix I I F) (x y : I → F) := x ⬝ᵥ K *ᵥ y
def mark (x : O → I → F) (y : I → F) (i : O) := x i ⬝ᵥ y
def mix (v : J → I → F) (d : J → F) (i : I) := d ⬝ᵥ (fun j => v j i)

theorem mixed (f : I → F) (v : J → I → F) (d : J → F) :
    f ⬝ᵥ mix v d = mark v f ⬝ᵥ d := by
  let A : Matrix J I F := Matrix.of v
  change f ⬝ᵥ (d ᵥ* A) = (A *ᵥ f) ⬝ᵥ d
  rw [dotProduct_comm,dotProduct_comm _ d,dotProduct_mulVec]

theorem mix_on (q : ∀ j, On S (v j)) (z : J → F) : On S (mix v z) :=
  fun _ m => sum_eq_zero (fun j _ => by dsimp only; rw [q _ _ m,mul_zero])

theorem mix_zero (v : J → I → F) : mix v 0 = 0 := by
  ext i; simp [mix]

theorem mixed_left (K : Matrix I I F) (v : J → I → F) (d : J → F) (x : I → F) :
    link K (mix v d) x = d ⬝ᵥ (fun j => link K (v j) x) := by
  unfold link
  rw [dotProduct_comm,mixed,dotProduct_comm]
  rfl

theorem mixed_right (g : Alt K) (v : J → I → F) (d : J → F) (x : I → F) :
    link K x (mix v d) = d ⬝ᵥ (fun j => link K x (v j)) := by
  rw [link,g.skew,← link,mixed_left,← dotProduct_neg]
  exact congrArg (fun w => d ⬝ᵥ w) (funext fun j => (g.skew _ _).symm)

theorem mix_sub (v : J → I → F) (d d' : J → F) :
    mix v (d-d') = mix v d - mix v d' := by ext; simp [mix,sub_dotProduct]

theorem chunk_nonzero (v : J → I → F) (z : ∀ j, v j ≠ 0) (j : J) :
    ∃ i, v j i ≠ 0 := Function.ne_iff.mp (z j)

theorem independent {Q : J → Finset I} (p : ∀ j, On (Q j) (v j))
    (z : ∀ j, v j ≠ 0) (a : Pairwise (fun i j => Disjoint (Q i) (Q j))) :
    ∀ d, mix v d = 0 → d = 0 := by
  classical
  intro d q
  ext j
  obtain ⟨k,t⟩ := chunk_nonzero v z j
  have m : k ∈ Q j := by_contra fun r => t (p j k r)
  have w := congrFun q k
  change (∑ l, d l * v l k) = 0 at w
  rw [sum_eq_single_of_mem j (mem_univ _)] at w
  · exact (mul_eq_zero.mp w).resolve_right t
  intro l _ c
  rw [p l k (fun u => disjoint_left.mp (a c) u m),mul_zero]

end NR15.Root.Hollow
