import Rank2.Internal.Spots

/-! The triangle rule and its consequences on a two-colored path. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K}
    {A C : Mid m K} {i j p q k r : Fin m} {u v : Bool} {t : K}
    {V U : Set (Fin m)} {ρ : Fin m → K}

theorem Aligned.scalar (h : Aligned A k i) : Pure (face A k i i) := by
  refine ⟨bias A i / gain A k i,h.toLive.solve h.toLive ?_⟩
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,h.reversed,smul_smul,
    div_mul_cancel₀ _ h.gain_ne,h.bias_eq]

theorem Color.ne (h : Color W u i j) (hs : Pure (W i i)) : i ≠ j := by
  rintro rfl
  cases u
  · exact h (by rw [hs.eq,adj_scalar])
  · exact h ⟨hs,hs⟩

theorem Color.adj (h : Color W true i j) (hp : Proper (W i j) (W j i)) :
    W j i = (W i j).adjugate := hp.resolve_left h

theorem Color.diff (h : Color W false i j) (hp : Proper (W i j) (W j i)) :
    diag (W i j) ≠ diag (W j i) := by
  intro he
  obtain ⟨hu,hv⟩ := hp.blue h
  apply h
  rw [hu.eq,hv.eq,he,adj_scalar]

structure Paint (W : Cells m K) (V : Set (Fin m)) : Prop extends Sound W V where
  wedge : ∀ i ∈ V, ∀ j ∈ V, ∀ p ∈ V, ∀ v, ¬Wedge W v i j p

theorem Solid.paint (hm : Rich K) (h : Solid A C ρ k V)
    (hg : ∀ i ∈ V, Live A k i) : Paint (face A k) V where
  proper := fun _ hi _ hj => h.pair hm.many hi hj (hg _ hi) (hg _ hj)
  scalar := fun _ hi => (h.align hm.many hi (hg _ hi)).scalar
  wedge := fun _ hi _ hj _ hp => h.noWedge hm hi hj hp (hg _ hi) (hg _ hj) (hg _ hp)

theorem Paint.sym (h : Paint W V) (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V)
    (hc : Color W u i j) (hd : Color W (!u) i p) (hn : ¬Color W u j p) :
    Identical W i j p := by
  by_contra he
  exact h.wedge i hi j hj p hp u ⟨hc,hd,hn,he⟩

theorem Paint.forced (h : Paint W V) (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V)
    (hc : Color W u i j) (hd : Color W (!u) i p) (he : Color W (!u) j p) :
    Identical W i j p :=
  h.sym hi hj hp hc hd (by simpa using he.excludes (h.proper _ hj _ hp))

structure Path4 (W : Cells m K) (i j p q : Fin m) : Prop where
  ij : Color W true i j
  pj : Color W true p j
  pq : Color W true p q
  ip : Color W false i p
  iq : Color W false i q
  jq : Color W false j q

theorem Path4.jump (h : Path4 W i j p q)
    (hz : Jump W Z p t V) (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V) (hq : q ∈ V) :
    Path4 Z i j p q :=
  ⟨hz.forward _ hi _ hj _ h.ij,hz.forward _ hp _ hj _ h.pj,hz.forward _ hp _ hq _ h.pq,
    hz.forward _ hi _ hp _ h.ip,hz.forward _ hi _ hq _ h.iq,hz.forward _ hj _ hq _ h.jq⟩

end Rank2.Internal.Star
