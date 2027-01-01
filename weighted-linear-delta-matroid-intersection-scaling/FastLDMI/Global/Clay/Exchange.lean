import FastLDMI.Global.Clay.Archive

/-! # Exact forward and return laws with no free saved matrix -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}
    {w₀ : Sheet V U W K} {solver : Heavy.Solver U K}
    {ω : Axis W} {p₀ : Press.Layout U W} {src : (U → K) → ℕ → K}

open Delivery
variable {gift : Gift V W K} {S : Finset ℕ} {lo : Finset V}
    {G' E' : Matrix W V K} {Z' : Info V K} {σ τ : Stage W K} {raw : W → V}

variable (t₀ : Installed γ H C h w₀ X Y s op u p src p₀ gift)
    (v₀ : Good γ C h ι w₀)


structure RoundTrip (C : Finset V) (ι : V → W) (r : List W) (X Y : Info V K)
    (σ τ : Stage W K) : Prop where
  place : ∀ F : Matrix W V K, Visible C ι F X → Clear r F →
    Visible C ι (σ.image F) Y ∧ Saved C ι r X σ (σ.image F) ∧
      Unchanged C ι r F (σ.image F)
  remove : ∀ F : Matrix W V K, Visible C ι F Y → Saved C ι r X σ F →
    Visible C ι (τ.image F) X ∧ Clear r (τ.image F) ∧ Unchanged C ι r F (τ.image F)

include t₀ v₀

theorem Installed.row (z : Visible C ι F' X) (i : U) (j : V) :
    gift.up.image F' (ι (w₀.e i)) j =
      (X.jump w₀.x w₀.e w₀.k p w₀.φ w₀.len u op.price *ᵥ (X.physical.col j ∘ w₀.e)) i := by
  have e : F'.col j ∘ p₀.live = X.physical.col j ∘ w₀.e := by
    rw [t₀.address v₀]
    exact funext fun i => congrFun (z _ (v₀.span.mem i)) j
  rw [← e,← show p₀.live i = ι (w₀.e i) from congrFun (t₀.address v₀) i,t₀.up]
  change ((Stage.image _ _).col j) (p₀.live i) = _
  rw [Feed.image_col]
  exact Press.projected t₀.assigned.toPlaced t₀.core _

theorem Installed.project (a : Badge.Contained (inside C) X) (z : Visible C ι F' X) :
    Visible C ι (gift.up.image F') Y := by
  intro i h
  obtain ⟨i,rfl⟩ := v₀.span.fill _ h
  funext j
  rw [t₀.row v₀ z i j]
  by_cases b : j ∈ C
  · obtain ⟨j,rfl⟩ := v₀.span.fill _ b
    exact (congrFun (congrFun t₀.fork.physical i) j).symm
  have m : X.physical.col j ∘ w₀.e = 0 :=
    funext fun u => (a _ (v₀.span.mem u) _ b).2.1
  rw [m,mulVec_zero,(t₀.fork.off _ (v₀.span.mem i) _ b).2.1]
  rfl

theorem Installed.reverse (a : Badge.Contained (inside C) X)
    (r : Function.LeftInverse raw ι)
    (z : Visible C ι F' Y) (u : Saved C ι w₀.pool X gift.up F') :
    gift.down.image F' = restore C ι raw w₀.pool X F' := by
  let R := restore C ι raw w₀.pool X F'
  have c : Visible C ι R X := restore_visible r v₀.pool C X F'
  have b : Clear w₀.pool R := restore_clear _ _ _ _ _ _
  have m : gift.up.image R = F' := by
    apply Matrix.ext
    intro i₀ j₀
    suffices gift.up.image R i₀ = F' i₀ from congrFun this j₀
    revert i₀
    intro i
    by_cases g : i ∈ w₀.pool
    · obtain ⟨G,w,f,j⟩ := u
      exact (t₀.remember v₀ c w b f i g).trans (j i g).symm
    by_cases t : i ∈ C.image ι
    · obtain ⟨i,w,rfl⟩ := mem_image.mp t
      exact (t₀.project v₀ a c _ w).trans (z _ w).symm
    rw [t₀.same v₀ R i t g]
    funext j
    unfold R
    rw [restore,of_apply,if_neg g,if_neg t]
  exact (congrArg gift.down.image m.symm).trans (t₀.undo b)

theorem Installed.roundTrip (a : Badge.Contained (inside C) X)
    (r : Function.LeftInverse raw ι) : RoundTrip C ι w₀.pool X Y gift.up gift.down := by
  constructor
  · intro F z p; exact ⟨t₀.project v₀ a z,⟨F,z,p,fun _ _ => rfl⟩,t₀.same v₀ F⟩
  intro F z p
  rw [t₀.reverse v₀ a r z p]
  refine ⟨restore_visible r v₀.pool C X F,restore_clear _ _ _ _ _ _,?_⟩
  intro i m n
  funext j
  rw [restore,of_apply,if_neg n,if_neg m]

end
end FastLDMI.Global.Clay
