import NR15.Tier.EvenMatch
import NR15.Tier.EvenSplit
import NR15.Tier.Pivot

/-!
One fixed projection on the full response vectors. The candidate
coordinates with the same original tag are added. This is independent
of the selection including in the case of missing or repeated tags.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Ordinary
open Matrix Set Sum NR53.Skew
variable {F B W Y D : Type} [Field F]

def originalTag (leg : Y → B ⊕ W) : Axes B Y → Axes B W
  | inl i => inl i
  | inr none => inr none
  | inr (some j) => raw (leg j)

theorem copies_origin (U : Set B) (w : Bool) (e : D → Y) (leg : Y → B ⊕ W) :
    originalTag leg ∘ copies U w e = tag U (w = true) (leg ∘ e) := by
  funext i
  rcases i with (⟨b,c⟩|⟨u,c⟩|j)
  · cases c <;> rfl
  · cases c <;> rfl
  · rfl

variable [Fintype B] [Fintype W] [Fintype Y]
  [DecidableEq B] [DecidableEq W] [DecidableEq Y]

def uncopy (F : Type) [Field F] (w : Bool) (leg : Y → B ⊕ W) :
    (Ambient B Y → F) →ₗ[F] (Option (B ⊕ W) → F) :=
  (lookup F (original w)).comp (project F (originalTag leg))

def report (F : Type) [Field F] (w : Bool) (leg : Y → B ⊕ W) :
    (Ambient B Y → F) →ₗ[F] (B ⊕ W → F) :=
  (forgetTrial F _).comp (uncopy F w leg)

variable {w : Bool} {U : Set B} {e : D → Y} {leg : Y → B ⊕ W}
  [Fintype (Sel U (w = true) D)] {z : Rows B ⊕ Sel U (w = true) D → F}

theorem uncopy_diagram (w : Bool) (leg : Y → B ⊕ W)
    (e : D → Y) (U : Set B) [Fintype (Sel U (w = true) D)]
    (z : Rows B ⊕ Sel U (w = true) D → F) :
    uncopy F w leg (diagram F (copies U w e) z) =
      readOdd F w U (w = true) (leg ∘ e) z := by
  have eq : project F (originalTag leg) (diagram F (copies U w e) z) =
      project F (tag U (w = true) (leg ∘ e)) z := by
    ext i
    cases i with
    | inl r => rfl
    | inr j =>
      change gather F (originalTag leg) (gather F (copies U w e) (z ∘ inr)) (inr j) =
        gather F (tag U (w = true) (leg ∘ e)) (z ∘ inr) (inr j)
      rw [gather_comp, copies_origin]
  simp only [uncopy, readOdd, LinearMap.comp_apply, eq]

variable {K : Matrix B W F} {f : B ⊕ W → F}

theorem report_invalid (bad : ¬ Valid U (w = true) (leg ∘ e) w)
    (h : Response F (nullspace (ordinary w K f U (w = true) (leg ∘ e))) z) :
    report F w leg (diagram F (copies U w e) z) = 0 := by
  rw [report, LinearMap.comp_apply, uncopy_diagram, invalid bad h, map_zero]

variable [Fintype D] {v : Option D → F}

theorem report_valid (good : Valid U (w = true) (leg ∘ e) w)
    (mono : MonoTrial w f)
    (h : Response F (nullspace (ordinary w K f U (w = true) (leg ∘ e))) z)
    (g : Response F
      (nullspace (border ((bipartite K).submatrix (leg ∘ e) (leg ∘ e)) (f ∘ leg ∘ e))) v) :
    ∃ t : F, t ≠ 0 ∧ report F w leg (diagram F (copies U w e) z) =
      t • forgetTrial F _ (gather F (Option.map (leg ∘ e)) v) := by
  obtain ⟨t,n,eq⟩ := reduction id good mono h g
  exact ⟨t,n,by rw [report, LinearMap.comp_apply, uncopy_diagram, eq, map_smul]⟩

end NR15.Tier.Ordinary
