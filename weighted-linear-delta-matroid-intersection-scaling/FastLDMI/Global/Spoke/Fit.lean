import FastLDMI.Global.Spoke.Assemble

/-! # Correctness of the two cached branch programs -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}

    {Z : V → Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}

variable {p₁ : U}
    (br : Branch P (Isle.inside C) h q M l₀ φ x L)
    (head : e k = h) (rev : Function.LeftInverse ind e)
    (rd : Badge.Ready P (Isle.inside C) x L X)
    (t₀ : Types l C x.m) (d₀ : Range γ H C x.m X Z)
    (b₁ : Badge.Fork (Isle.inside C) X Y e k p₁ x φ l₀ s u op.price)
    (j₁ : Heavy.Issued k s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e)
      (x.q (e k)) u op γ)
    (best : Top C x.m (e b))
    (t₁ : Press.Computes (60*(γ+1)*(a.len+1)) (X.jump x e k p₁ φ l₀ u op.price) p)
include br head rev rd t₀ d₀ b₁ j₁ best t₁

theorem issue_ok (v : Axis V) :
    (issue v a e ind k x.m φ l₀ l Z op p).Ensures
      (Fits γ (H+1) C h Y) (40+v.len*56+a.len*11) := by
  refine ⟨?_,issue_le ..⟩
  simp only [issue,mkCell,bind_val,ref_val,(project_ok ..).1,(gather_ok ..).1]
  refine ⟨?_,?_,bundle_ok a br rd b₁ t₀ t₁ (fun _ p => (d₀ _ p).matrix),
    harvest_ok a br rd.contained b₁ j₁ rev head best (fun _ p => (d₀ _ p).support)⟩
  · intro i y
    obtain ⟨i,rfl⟩ := b₁.span.fill _ y
    have u := congrFun b₁.rates i
    simpa [prices,tab_val,rev i,Pulse.read,test_val,equal,intAdd,intSub,grow] using u.symm
  intro i y
  obtain ⟨i,rfl⟩ := b₁.span.fill _ y
  simp [heights,tab_val,Pulse.read,rev i,test_val,equal,j₁.ranks,b₁.stamp.height]

end
end FastLDMI.Global.Spoke
