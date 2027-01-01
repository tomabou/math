import FastLDMI.Tier.Track.Small

/-! # Independent non-scalar responses before and after a principal pivot -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}


variable {σ : Rewrite.Selection V K}
    {a₀ : Axis V} {T₀ : Finset (Fin m₀)} {X : Stream.Square K m₀ a}
    {v₀ : Reform.Archive K a m₀} {R₀ : Matrix (Fin a) (Fin m₀) K}

def FullPrice (T : Polar.Table V K) (D : Finset V) := T.legal D ∧ Active T D

theorem twin (g : Polar.Table.Relation T S D A) (u : Preserves T.q S.q A)
    (a : S.legal ∅) (b : T.legal ∅)
    (x : S.Exact ∅ (graph ∅ 0)) (y : T.Exact ∅ (graph ∅ 0))
    {c : ℤ} (l : Polar.Layer R S.q c P) (m : Same R (S.state D)) (n : Armed P) :
    FullPrice S D ∧ FullPrice T D := by
  have e : (∅:Finset V) ∆ D = D := by ext; simp [mem_symmDiff]
  have w := (g.inv u.toIso).exact u.inv b y
  rw [e] at w
  have t := Active.match w l m n
  have p := g.legal b
  rw [e] at p
  have q := (g.inputs ∅).mpr a
  rw [e] at q
  exact ⟨⟨p,t⟩,⟨q,t.reversed g u a b x y⟩⟩

theorem old_tag (h : Route.Step policy x s y) (p : s.frame = none) :
    ∃ f c, y.nodes s.item.hub = .fork s.item.len f s.item.low c := by
  cases h with
  | openAt u =>
    cases u.disk with
    | ordinary t => exact ⟨_,_,t⟩
    | packet => contradiction

theorem free_tag {m : V → Twig V K} (u : Stored E Y c h q N (.fork l f x₀ m)) (w : EmptyOn Y c) :
    ∃ A, Tier.Branch E c h q N l f x₀ A ∧ Cache E Y c ⟨x₀,m⟩ A := by
  apply u.regular rfl
  intro n
  have y := n h u.face.center
  rw [w _ u.face.center] at y
  contradiction

theorem closed_price (s : Arbor.Span (Rewrite.area z α) ρ)
    (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Rewrite.Marked z e T₀ v₀ (α.val+1) u) :
    Preserves (u.q ∘ ρ) ((z.stage (α.val+1)).q ∘ ρ)
      (block ρ (Rewrite.transport z e T₀ v₀ (α.val+1) α.isLt)) := by
  have y := r.on_group α.isLt (Rewrite.via e _ α.isLt _ (Rewrite.scope_closed z α))
    (Rewrite.encode s e)
  rw [Rewrite.price_at] at y
  rw [Rewrite.transport,block_block,g.price]
  exact y

theorem relate (s : Arbor.Span c ρ)
    (x : Stored E Y c h q N j₀)
    {j₁ : Twig V K}
    (d : ∀ i, c i → E.mate i ≠ i) (k : Rewrite.Fits σ c E)
    (r : Rewrite.Segment σ c E q Z i p N₀ j₁ w)
    (t : block ρ N₀ = block ρ A * block ρ N * turn K (pull ρ σ.pick)) :
    Polar.Table.Relation ((σ.updated w).tile ρ p N₀) (E.tile ρ q N)
      (pull ρ σ.pick) (block ρ A) :=
  Rewrite.Regular.relation ⟨k,x.face.mate,d,r.together⟩ s r.balance t


end
end FastLDMI.Tier.Track
