import FastLDMI.Tier.Dues.Amount

/-! # Metered sparse replay from the large grid to the exportable archive -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Dues
open Surface Sectional Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}
  {w₀ : Reform.Archive K k m} {u₀ M₀ N₀ : ℕ} {C₀ B₀ S₀ T₀ ε : ℝ}
  {g₀ : MM.Kernels} {d₀ : MM.Bank}


variable [DecidableEq K]
variable {H₀ j : ℕ}

def produce (g : Kernels) (pos : 0 < m) (H : ℕ) (t : Policy) (r : Axis V)
    (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k)
    (x : Traverse.State V K) (A : Square K m k) := do
  let G ← Pass.mark t r e D F A
  let v ← Visible.prepare g t r e D F x G
  let q ← ref x.q
  let d ← ref g.menu
  let o ← Forced.plan pos t r e D F q v
  let l ← ref H
  Surface.post d l t r e D F o v

def agrees (z : Route.Locus t F) (r : Axis V) (e : V ≃ Fin m) (R : Matrix V V K)
    (X : Square K m k) (D : Finset (Fin m)) (x : Reform.Archive K k m) :=
  ∃ y W, Replay.Run z r e R X D y W ∧ Surface.Mirrors x y

theorem produce_trace
    (b : Reform.Conditions g₀ ε S₀ T₀ B₀ C₀ m N₀ H M₀ u₀ j)
    (u : Route.Candidate z r e R X D) (n : z.contact = Route.roots (z.stage 0))
    (d : Regular t F) (w : Thin z) (g : Reform.Geometry e F H₀)
    (v : covered F H₀) (q : (Contact.upperZone t e F).Bounded H) :
    let a := produce g₀ b.pos H t r e D F (z.stage 0) (Focus.primary t r e F R)
    ∃ y W, Replay.Run z r e R X D y W ∧ Surface.Mirrors a.val y ∧
      a.time ≤ amount B₀ C₀ ε N₀ M₀ u₀ j H₀ t r e D F y.plan := by
  obtain ⟨x,a⟩ := Pass.mark_spec d r e D (result_alt (seed_alt _ e u.alt)
    (Focus.upper t r e F k le_rfl))
  change (Pass.mark t r e D F (Focus.primary t r e F R)).val = middle t r e D F R at x
  change (Pass.mark t r e D F (Focus.primary t r e F R)).time ≤ _ at a
  obtain ⟨v₁,a₁⟩ := Visible.prepare_spec b d g.size v u n
  obtain ⟨y₁,a₂⟩ := Forced.plan_spec d w u b.pos g v₁
  obtain ⟨v₂,a₃⟩ := Surface.post_spec d v₁ y₁ (b.scale g.size).sweep g.packed q g.size
  refine ⟨_,_,Surface.trace v₁ u y₁,?_,?_⟩
  · simp only [produce,bind_val,ref_val,x]
    exact v₂
  simp only [produce,bind_time,ref_val,ref_time,x,amount]
  unfold Surface.ghost
  dsimp only
  omega

def funds (z : Route.Locus t F) (r : Axis V) (e : V ≃ Fin m)
    (R : Matrix V V K) (X : Square K m k) (D : Finset (Fin m)) :=
  ∀ y W, Replay.Run z r e R X D y W →
    (∑ i, Track.eligible z (pull e D) i) ≤ Track.allowance z (pull e D) ∧
    (∑ i, Track.replacement z e D y i) ≤ Track.allowance z (pull e D)

theorem produce_spec
    (b : Reform.Conditions g₀ ε S₀ T₀ B₀ C₀ m N₀ H t.threshold u₀ j)
    (u : Route.Candidate z r e R X D) (n : z.contact = Route.roots (z.stage 0))
    (d : Regular t F) (w : Thin z) (g : Reform.Geometry e F H₀) (h : H₀ ≤ 2*t.threshold)
    (v : covered F H₀) (q : (Contact.upperZone t e F).Bounded H)
    (p : funds z r e R X D) :
    (produce g₀ b.pos H t r e D F (z.stage 0) (Focus.primary t r e F R)).Ensures
      (agrees z r e R X D) (bill B₀ C₀ ε N₀ m k (degree D F) t.threshold u₀ j) := by
  obtain ⟨y,W,r₀,f,a⟩ := produce_trace b u n d w g v q
  obtain ⟨c,t⟩ := p y W r₀
  exact ⟨⟨y,W,r₀,f⟩,a.trans (amount_le _ _ _ _ _ _ d w g.size h r₀ c t)⟩

end
end FastLDMI.Tier.Dues
