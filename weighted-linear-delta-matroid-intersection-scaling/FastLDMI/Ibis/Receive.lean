import FastLDMI.Ibis.Rank

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Ibis
open Global.Finder Arms Polar Reef Crag
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]


open Crane
variable {l : List U} {r : Fin l.length → U} {M : List (Crane.V l)}
    {o : Plan S h l r} {c : Crown S h l M} {L' : Ledger U (Crane.V l) K}
    {z₀ : Correct (context S B q h k p l r M) (Weir.full univ (lift l f) (inl h)) L'}

def support (S : Slots U) (h : U) (l : List U) (e : Ink U (Crane.V l) K) :=
  decode S h l e.pick

include w o

theorem achieve (b : S.Allowed d) (s : S.Success B f d x) :
    Shoal.Won (hub S l) (form l r B) (Weir.full univ (lift l f) (inl h))
      (lift l x) (encode S h l d) := by
  have g := go (w:=w) (t:=o) b s
  refine ⟨⟨subset_univ _,g.1,?_⟩,g.2⟩
  obtain ⟨i,v⟩ := nonempty_iff_ne_empty.mpr (Ibis.nonempty s)
  exact ⟨inl i,Port.spread_mem.mpr (.inr (mem_image_of_mem _ (descend h b v)))⟩

include c z₀

theorem received : Rules S B f q h k p L' (support S h l) := by
  refine ⟨z₀.useful,z₀.hue,?_,?_,?_,z₀.order,?_,z₀.ordinary,z₀.hides,z₀.free,z₀.line⟩
  · intro x a d m u
    have v := go (w:=w) (t:=o) m u
    exact z₀.silent _ a ⟨_,subset_univ _,v.1,v.2⟩
  · intro x e y
    obtain ⟨b,t₀⟩ := z₀.best x e y
    have b₀ : Live S B f x l r e.pick := ⟨b.1.legal,b.2⟩
    obtain ⟨a₀,v⟩ := back (w:=w) (t:=o) b₀
    refine ⟨a₀,v,fun d m n s => ?_⟩
    have y' := more (w:=w) (t:=o) (c:=c) a₀ m n
    rw [reapply (w:=w) (t:=o) b₀] at y'
    have e' := t₀ _ y' (achieve (w:=w) (o:=o) m s)
    unfold support
    rw [e',undo (w:=w) (t:=o) m]
  · intro i b
    obtain ⟨m,n,v,_⟩ := z₀.named _ b
    have y : inl i ∈ M := (arm_list.mp m).2
    obtain ⟨g,p⟩ := (Crown.left (c:=c)).mp y
    exact ⟨g,p,n,v⟩
  intro P e R eq i m x n j b t₁ δ r₀
  obtain ⟨d,z,g,u,_⟩ := r₀
  have t₀ := (arm_list.mp (z₀.named _ (occurs.mk eq m)).1).1
  have ne : j ≠ h := fun y => only g _ z (b.trans y.symm)
  have t₂ : inl j ∈ arms S h l M := arm_list.mpr ⟨t₀,(Crown.left (c:=c)).mpr ⟨b,ne⟩⟩
  apply z₀.pass P e R eq i m x n _ t₂ _ _ ((major_mem (w:=w) (t:=o) g b ne).mpr z)
    (achieve (w:=w) (o:=o) g u)
  rcases t₁ with j|⟨rfl,j⟩
  · exact .inl j
  exact .inr ⟨rfl,j⟩

end
end FastLDMI.Ibis
