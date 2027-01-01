import FastLDMI.Small.Exterior

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}

def joined (C : Finset V) (x : Store V K) (S : V → Answer V K) : Store V K :=
  ⟨⟨unionM x.m S,unionQ x.m S,Matrix.of fun i j =>
    if x.m i = x.m j then (S (x.m i)).out.B i j else middle C x S i j⟩,
    fun i => (S (x.m i)).out.nodes i⟩

namespace Children
variable (w : Children r P Q C x L S Z)
include w

theorem fees (g : i ∈ C) (l : j ∈ C) (n : (joined C x S).B i j ≠ 0) :
    -(joined C x S).q i ≤ (joined C x S).q j := by
  simp only [joined,Matrix.of_apply] at *
  split at n
  · rename_i d
    unfold unionQ; rw [← d]
    exact (w.known _ (source w.old.toSurface g)).forest.price _ _
      (mem_part.mpr ⟨g,rfl⟩) (mem_part.mpr ⟨l,d.symm⟩) n
  classical
  exact w.middle_price (Span.subtype (inside C)) (i:=⟨i,g⟩) (j:=⟨j,l⟩) n

theorem inner (s : Span (inside C) e) {a₀ b₀ : U} (p : x.m (e a₀) = x.m (e b₀)) :
    (S (x.m (e a₀))).out.B (e a₀) (e b₀) =
    exterior (unionM x.m S ∘ e) ((blockMap x.m Z).submatrix e e)
      (Q.mat.submatrix e e) a₀ b₀ := by
  let k := x.m (e a₀)
  let v : Part (x.m ∘ e) k → U := Subtype.val
  have d := sub_exterior (m:=unionM x.m S ∘ e) (A:=Q.mat.submatrix e e)
    ((block_local Z x.m e).border k) (w.unit s) (Span.subtype _)
  have eq₁ : (unionM x.m S ∘ e) ∘ v = (S k).out.m ∘ childIndex x.m e k := by
    funext t
    change (S ((x.m ∘ e) t)).out.m _ = _
    rw [t.property]; rfl
  have eq₂ := piece_block x.m Z e k
  change ((blockMap x.m Z).submatrix e e).submatrix v v = _ at eq₂
  rw [eq₂,eq₁] at d
  have r := (w.known _ (source w.old.toSurface (s.mem a₀))).forest.contact (child_span s x.m k)
  exact congrFun (congrFun (r.trans d.symm) ⟨a₀,rfl⟩) ⟨b₀,p.symm⟩

theorem contact (s : Span (inside C) e) :
    (joined C x S).B.submatrix e e =
    exterior (unionM x.m S ∘ e) ((blockMap x.m Z).submatrix e e)
      (Q.mat.submatrix e e) := by
  ext i j
  simp only [joined,submatrix_apply,Matrix.of_apply]
  split
  · exact w.inner s (by assumption)
  rename_i n
  have a := congrFun (congrFun (w.middle_sub s) i) j
  exact a.trans (by
    simp only [exterior,of_apply,Function.comp_apply,if_neg n,
      if_neg (mt (w.refines (s.mem i) (s.mem j)) n)])

theorem forest : Forest Q (inside C) (joined C x S) (blockMap x.m Z) := by
  have a : Alt Q.mat := by rw [w.raise.mat]; exact w.raise.alt
  exact ⟨⟨fun _ p => w.fixed p,fun _ p => (w.stored p).face a,
    fun _ _ p d => w.block p d,fun _ _ p d => w.fees p d,w.contact⟩,
    fun _ p => w.stored p⟩

theorem normal : Tier.Normal r .empty (inside C) (joined C x S) := fun _ p => w.clipped p

end Children


end
end FastLDMI.Small
