import NR15.Tier.EvenSwap
import NR15.Tier.Projection

/-!
Recover all row coordinates and both coordinates of each input pair
in a common ambient space. The omitted trial pair (white trial only)
contributes at most an isolated extra row, which the decoder kills.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Ordinary
open Matrix Set Sum NR53.Skew
variable {F B W Y K : Type} [Field F]
  [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W]
  {w : Bool} {U : Set B} {e : Y → W}
  {C : Matrix (B ⊕ B) W F} {g : Both B W → F}

abbrev Ambient (B W : Type) := Rows B ⊕ Axes B W

def embed (C : Matrix (B ⊕ B) W F) (w : Bool) (g : Both B W → F) :
    (Option (Both B W) → F) →ₗ[F] (Ambient B W → F) :=
  (lift (extend w C g) id).comp (gather F (swapAxes w))

def recover (F B W : Type) [Field F] [DecidableEq B] [DecidableEq W] [Fintype B] [Fintype W]
    (w : Bool) : (Ambient B W → F) →ₗ[F] (Option (Both B W) → F) :=
  (lookup F (swapAxes w)).comp (project F id)

theorem recover_embed (z : Option (Both B W) → F) : recover F B W w (embed C w g z) = z := by
  have pr (x : Axes B W → F) : project F id (lift (extend w C g) id x) = x := by
    ext i
    cases i with
    | inl r => rfl
    | inr j => exact gather_tag Function.injective_id _ (inr j)
  simp only [recover, embed, LinearMap.comp_apply, pr]
  ext i
  exact gather_tag (swap_inj w) _ _

variable {D : Type} [Fintype D]

def diagram (F : Type) [Field F] (t : D → Axes B W) :
    (Rows B ⊕ D → F) →ₗ[F] (Ambient B W → F) where
  toFun z := Sum.elim (z ∘ inl) (gather F t (z ∘ inr))
  map_add' x y := by
    have h : (x + y) ∘ inr = (x ∘ inr : D → F) + y ∘ inr := rfl
    ext i
    cases i <;> simp [h]
  map_smul' t x := by
    have h : (t • x) ∘ inr = t • (x ∘ inr : D → F) := rfl
    ext i
    cases i <;> simp [h]

theorem recover_diagram (t : D → Axes B W) (z : Rows B ⊕ D → F) :
    recover F B W w (diagram F t z) = lookup F (swapAxes w) (project F t z) := by
  have pr : project F id (diagram F t z) = project F t z := by
    ext i
    cases i with
    | inl r => rfl
    | inr j => exact gather_tag Function.injective_id _ (inr j)
  simp only [recover, LinearMap.comp_apply, pr]

theorem diagram_kernel (A : Matrix (Rows B) (Option W) F)
    (t : D → Axes B W) {z : Rows B ⊕ D → F}
    (hz : nullspace (bipartite (data A t)) z) :
    diagram F t z = lift A id (project F t z) := by
  have h := ((kernel _ _ _).mp hz).1
  ext i
  cases i with
  | inl r => rfl
  | inr j => exact congrFun h j

variable [Fintype (Sel U (w = true) Y)]
  {z : Rows B ⊕ Sel U (w = true) Y → F}
  {v : Option (Both B W) → F}

theorem lift_response (mono : MonoTrial w g) (inj : Function.Injective e)
    (h : Response F (nullspace (bipartite (data (extend w C g) (copies U w e)))) z)
    (p : Response F (padded (border (bipartite C) g) (toggles U e)) v) :
    ∃ t : F, t ≠ 0 ∧ diagram F (copies U w e) z = t • embed C w g v := by
  have a := project_response (copies_inj inj) h
  rw [active_eq, ← swapped] at a
  have b := padded_submatrix (bipartite (extend w C g)) (swap_inj w) (toggles U e)
  rw [border_extend C mono] at b
  obtain ⟨t,nt,r⟩ := a.ratio (b.transport p)
  refine ⟨t,nt,?_⟩
  by_cases n : z = 0
  · rw [n, map_zero] at r
    rw [n, map_zero]
    exact (map_zero _).symm.trans ((congrArg (lift (extend w C g) id) r).trans
      (map_smul _ _ _))
  rw [diagram_kernel _ _ (h.line n).kill, r, map_smul]
  rfl

theorem embed_greedy {L : Type} [LinearOrder K] {v : L → Option (Both B W) → F}
    {z : L → Ambient B W → F}
    (sc : ∀ y, ∃ t : F, t ≠ 0 ∧ z y = t • embed C w g (v y)) (key : L → K) :
    greedy F z key = greedy F v key := by
  rw [greedy_of_rescale (v := embed C w g ∘ v) F sc key]
  exact greedy_map_of_left _ (recover F B W w) (fun y => recover_embed _) key

end NR15.Tier.Ordinary
