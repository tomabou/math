import Rank2.Forest.ExposureCorner

/-! The generic chart is a star or has a fork witnessing failure
of star compatibility. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)

variable {X Y T V : Set (Fin m)}


theorem roots (hg : Good W) (hc : Star.Spread (Edge W) Set.univ)
    (hp : Crosses W) (ha : Open W)
    (hf : Fork W x y r) (he : Edge W x u) (hn : ¬Edge W y u) :
    Roots W x y r := by
  obtain ⟨X,h,hx,hu⟩ := side hg hf he hn
  have hr : r ∉ X := fun h' => hg.absent (h.large _ h') hf.right
  have hX : X.Nontrivial := ⟨x,hx,u,hu,fun e => he (e ▸ hg.alternates.diag _)⟩
  have hY : Xᶜ.Nontrivial := ⟨y,h.away hg,r,hr,fun e => hf.right (e ▸ hg.alternates.diag _)⟩
  obtain ⟨p,hp',q,hq,g⟩ := hp hf.left X hx hr hX hY
  obtain ⟨i,hi,j,hj,k,_,l,_,e⟩ := corner hg hf.left h.spread (h.other hg hc ⟨x,hx⟩)
    hx hr hp' hq g
  have hb := ha hf.left e.ku e.tl e.bad e.kt e.ul e.kl
  have hy : Edge W y j := hb.elim (h.out hi hj) (fun h' => h.out hx hj h'.2)
  refine ⟨hf.left,hf.right,hf.large,hf.small,X,h.spread,hx,h.away hg,hr,
    fun v hv => hg.absent (h.large _ hv),i,hi,j,hj,hy,?_⟩
  exact hg.violation hf (h.large i hi) e.bad hy hb

theorem generic : Generic := by
  intro m K _ a b C _ hv hl ha hp hc hm hz
  have h : Static a C b := ⟨⟨hv,ha⟩,hz⟩
  have hs := linked hl ha hc
  have he := crosses hl ha hp
  rcases select_fork h.silent hs he h.grow hm with hk | ⟨x,y,r,u,hf,hu,hn⟩
  · exact Or.inl hk
  exact Or.inr ⟨x,y,r,roots h.silent hs he h.still.open_ hf hu hn⟩

end Rank2.Expose

