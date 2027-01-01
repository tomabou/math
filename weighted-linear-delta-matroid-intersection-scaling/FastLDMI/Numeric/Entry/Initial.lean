import FastLDMI.Numeric.Entry.Canopy

/-!
# Fully materialized digit input and its correctness invariant

An initial table contains both the matrix and the local prices of its
individual coordinates. The input pair prices are kept in a separate
array supplied by scaling. The auxiliary terminal labels may be relabelled
bijectively without changing the completed family or the potential.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric.Entry

open Scaling

structure Initial (T V I K : Type) where
  tree : Tree T V
  site : I → V
  mat : Mat (Axes T I) K
  prices : Axes T I → ℤ

namespace Initial

variable {T U V I K : Type} {F : Finset I → Prop} {c : I → ℤ} {g : ℤ}

def relabel (e : U ≃ T) : Axes U I → Axes T I := Sum.map e id

def rename (S : Initial T V I K) (e : U ≃ T) : Initial U V I K :=
  ⟨⟨S.tree.verts,S.tree.edges,S.tree.src,S.tree.dst,S.tree.shade,S.tree.side,
       S.tree.pos ∘ e,S.tree.len⟩,
    S.site,fun i j => S.mat (relabel e i) (relabel e j),S.prices ∘ relabel e⟩

theorem placed (S : Initial T V I K) (e : U ≃ T) (x : Axes U I) :
    (S.rename e).tree.place (S.rename e).site x = S.tree.place S.site (relabel e x) := by
  rcases x with _|(_|_) <;> rfl

theorem inj (e : U ≃ T) : Function.Injective (relabel (I:=I) e) :=
  (Equiv.sumCongr e (Equiv.refl _)).injective

variable [Fintype U] [Fintype T] [Fintype I] {S : Initial T V I K}

def face (S : Initial T V I K) (l : ℤ) (c : I → ℤ) :=
  beginFace S.mat c (terminalSum S.prices) l

def floor (S : Initial T V I K) := total (terminalSum S.prices) univ + S.tree.lengthSum

omit [Fintype I] in
theorem floor_rename (S : Initial T V I K) (e : U ≃ T) : (S.rename e).floor = S.floor := by
  unfold floor total
  exact congrArg (· + (S.tree.lengthSum : ℤ)) (Equiv.sum_comp e (terminalSum S.prices))

variable [Field K] [DecidableEq U] [DecidableEq T] [DecidableEq I]

structure Cert (S : Initial T V I K) (F : Finset I → Prop)
    (c : I → ℤ) (g : ℤ) : Prop where
  family : Complete S.mat = F
  alt : Alt S.mat
  shape : S.tree.Shape
  sites : ∀ i, S.site i ∈ S.tree.verts
  odd : S.tree.OddCuts univ
  aligned : (S.tree.append S.site).Aligned univ S.prices
  safe : Fits S.tree S.site S.mat S.prices
  signed : pairSum S.prices = c
  lower : g ≤ S.floor

omit [DecidableEq U] [DecidableEq I] [Fintype I] [DecidableEq T] [Field K] in
theorem side_image (S : Initial T V I K) (e : U ≃ T) (h : V) :
    (S.rename e).tree.sideSet h = (S.tree.sideSet h).map e.symm.toEmbedding := by
  ext i
  simp [Tree.side_mem,rename]

omit [DecidableEq U] [Fintype I] [Field K] in
theorem axes_image (e : U ≃ T) (s : Finset I) :
    (axes univ s).image (relabel e) = axes univ s := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨i|(i|i),h,rfl⟩ <;> simp_all [relabel]
  · rintro h
    rcases x with x|(i|i)
    · exact ⟨inl (e.symm x),by simp,by simp [relabel]⟩
    · exact ⟨inr (inl i),by simpa using h,rfl⟩
    · exact ⟨inr (inr i),by simpa using h,rfl⟩

namespace Cert

variable (h : S.Cert F c g)
include h

omit [DecidableEq U] in
theorem rename (e : U ≃ T) : (S.rename e).Cert F c g := by
  refine ⟨?_,⟨fun _ => h.alt.diag _,fun _ _ => h.alt.skew _ _⟩,
    ⟨h.shape.size,h.shape.src_mem,h.shape.dst_mem,fun _ => h.shape.placed _,
      h.shape.colored,h.shape.cuts,h.shape.route⟩,h.sites,?_,?_,?_,h.signed,?_⟩
  · rw [← h.family]
    funext d
    apply propext
    have a : Reg S.mat ((axes univ d).image (relabel e)) ↔ Complete (S.rename e).mat d :=
      reg_image (inj e) (fun _ _ _ _ => rfl)
    rw [← a,axes_image]
    rfl
  · intro j hj pos
    change ((S.rename e).tree.sideSet j).card % 2 = 1
    rw [side_image,card_map]
    exact h.odd _ hj pos
  · intro i _ j _
    change ((S.rename e).prices i + (S.rename e).prices j -
      ((S.rename e).tree.metric ((S.rename e).tree.place (S.rename e).site i)
        ((S.rename e).tree.place (S.rename e).site j) : ℤ)) % 2 = 0
    rw [placed,placed]
    exact h.aligned (relabel e i) (mem_univ _) (relabel e j) (mem_univ _)
  · intro i j edge
    rw [placed,placed]
    exact h.safe _ _ edge
  · rw [floor_rename]
    exact h.lower

theorem valid (ok : ∃ s, F s) (b : I → ℤ) (l : ℤ)
    (eq : c = marked b (fun _ => l)) : Valid S.mat b S.tree (S.face l c) := by
  have valid := h.safe.valid h.alt h.shape h.odd (by
    intro i _ j _
    have a := h.aligned (inl i) (mem_univ _) (inl j) (mem_univ _)
    change (S.prices (inl i) + S.prices (inl j) - (S.tree.distance i j : ℤ)) % 2 = 0 at a
    unfold terminalSum
    omega) (h.signed.trans eq) (by rw [h.family]; exact ok)
  rw [h.signed] at valid
  exact valid

omit [DecidableEq T] [DecidableEq I] in
theorem potential (w : I → ℤ) (l : ℤ) :
    g ≤ ((S.face l c).snap S.tree).potential w := by
  rw [face,initialPotential]
  exact h.lower

end Cert
end Initial
end FastLDMI.Numeric.Entry
