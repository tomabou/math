import FastLDMI.Tier.Rewrite.Convert

/-! # Restricting the recorded fan and optional packet to its component -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse Polar.Frontier
variable {m : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {v : Batch.Frame V K} {d : Disk V K} {p' q' : V → ℤ}
  {policy : Policy} {z z' : Traverse.State V K} {view : Traverse.View V K}
  {n₀ n₁ : ℕ}


def Scope (s : Traverse.Entry V K) (C : V → Prop) := ∀ i, C i ↔ i ∈ s.item.scope

omit [Fintype V] [Fintype U] [DecidableEq U] [Field K] in
theorem encode (b : Span C a) (e : V ≃ Fin m) :
    Span (C ∘ e.symm) (e ∘ a) := by
  refine ⟨e.injective.comp b.inj,fun i => by simpa using b.mem i,?_⟩
  intro i c
  obtain ⟨j,w⟩ := b.fill (e.symm i) c
  exact ⟨j,by simp [w]⟩

namespace Scope
variable (g : Scope s C) (b : Span C a)
include g b

omit [Fintype V] in
theorem index (e : V ≃ Fin m) : Span (Trial.region e s) (e ∘ a) := by
  rw [show Trial.region e s = C ∘ e.symm by ext i; exact (g _).symm]
  exact encode b e

theorem turn (e : V ≃ Fin m) {j : V} (h : a h₀ = j) :
    block (e ∘ a) (Polar.turn K {e j}) = Polar.turn K {h₀} := by
  have y : pull (e ∘ a) {e j} = {h₀} := by
    ext i; simp [pull,←h,e.injective.eq_iff,b.inj.eq_iff]
  rw [sub_turn (g.index b e),y]

theorem matrix (e : V ≃ Fin m) (t : Stream.Good s) (v : Batch.Frame V K) :
    (Trial.packet e s v).linear.submatrix (e ∘ a) (e ∘ a) =
      (v.collect s.item.hub).linear.submatrix a a ∧
    (Trial.packet e s v).skew.submatrix (e ∘ a) (e ∘ a) =
      (v.collect s.item.hub).skew.submatrix a a := by
  have y (i : U) : s.deck.group (a i) = s.item.hub := (t.group _).mpr ((g _).mp (b.mem i))
  constructor <;> ext i j <;> simp [Trial.packet,Emit.enlarged,Emit.domain,y]

theorem packet (e : V ≃ Fin m) (t : Stream.Good s) (r : s.frame = some v)
    (u : a h₀ = (v.collect s.item.hub).initial) (w : a h₁ = s.item.hub) :
    block (e ∘ a) (Stream.primary e s) = ((v.collect s.item.hub).pack a h₀ h₁).change := by
  have k := g.index b e
  have z := Trial.localize e t
  have f := confined_split (z.mixing v)
  have q := split_slide (supported_split (z.storage v))
  have l := Route.packet_valid e t v r
  obtain ⟨α,β⟩ := g.matrix b e t v
  rw [Stream.primary,r]
  change block (e ∘ a) (Trial.packet e s v).change = _
  rw [Packet.change,Sectional.block_mul k
      ((split_turn _ _).mul (q.mul (split_basis f))),
    Sectional.block_mul k (split_turn _ _),Sectional.block_mul k q,
    sub_basis k f l.basis.unit,sub_slide k,α,β]
  change block (e ∘ a) (Polar.turn K {e s.item.hub}) * _ *
    block (e ∘ a) (Polar.turn K {e (v.collect s.item.hub).initial}) = _
  rw [g.turn b e w,g.turn b e u]
  rfl

theorem motion (e : V ≃ Fin m) (t : Stream.Good s) (k : a h₀ = s.origin)
    (r : ∀ i, C i → s.item.row i = f i) :
    block (e ∘ a) (Stream.motion e s) =
      block (e ∘ a) (Stream.primary e s) * fuse h₀ (f ∘ a) (s.item.low.B.submatrix a a) := by
  have p := g.index b e
  have z := Trial.localize e t
  have y : Stream.base e s ∘ (e ∘ a) = f ∘ a := by
    ext i; simp [Stream.base,r _ (b.mem i)]
  have w : (Stream.contact e s).submatrix (e ∘ a) (e ∘ a) = s.item.low.B.submatrix a a := by
    ext i j
    simp [Stream.contact,fun i => (g _).mp (b.mem i)]
  rw [Stream.motion,Sectional.block_mul p (confined_split (Route.confined_primary t z)),
    sub_fuse p (show (e ∘ a) h₀ = e s.origin by simp [k]) (confined_split z.linear)
      (by simp [Stream.base,t.row]),y,w]

end Scope

end
end FastLDMI.Tier.Rewrite
