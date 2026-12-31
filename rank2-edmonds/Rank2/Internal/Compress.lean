import Rank2.Internal.Partition

/-! Compression preserves both connectivity and atomicity. The
compressed scalar transfer vanishes exactly for the original leaf.
A nonzero point of the smaller table extends by zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Bundle

variable {V W A : Type} [Monoid A] {G : Web V A} {H : Web W A}
    {P : Set V} {S T : Set W} {τ : W → V}
    {m k : ℕ} {K : Type} [Field K] {a : Left m K} {b : Right m K} {C : Mid m K}

structure Restricts (G : Web V A) (H : Web W A) (τ : W → V) : Prop where
  edges : ∀ i j, H.edge i j ↔ G.edge (τ i) (τ j)
  fits : ∀ i j u v, H.Fits i j u v ↔ G.Fits (τ i) (τ j) (τ u) (τ v)

theorem Restricts.lift (h : Restricts G H τ) (hb : H.Between S T) :
    G.Between (τ '' S) (τ '' T) := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ he _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  exact (h.fits ..).mp (hb _ hi _ hj ((h.edges ..).mpr he) _ hu _ hv)

theorem Restricts.atomic (h : Restricts G H τ) (ht : Function.Injective τ)
    (he : τ '' Set.univ = P) (ha : Atomic G P) : Atomic H Set.univ := by
  intro S hs hb
  have he' : τ '' (Set.univ \ S) = P \ (τ '' S) := by rw [Set.image_sdiff ht,he]
  have h₁ := h.lift hb
  rw [he'] at h₁
  have h₂ := ha _ ((Set.image_mono hs).trans he.subset) h₁
  rw [← he',ht.subsingleton_image_iff,ht.subsingleton_image_iff] at h₂
  exact h₂

theorem Restricts.linked (h : Restricts G H τ) (ht : Function.Injective τ)
    (he : τ '' Set.univ = P) (ha : Linked G P) : Linked H Set.univ := by
  intro S hs hn hn'
  have he' : τ '' (Set.univ \ S) = P \ (τ '' S) := by rw [Set.image_sdiff ht,he]
  have h₂ : (P \ (τ '' S)).Nonempty := he' ▸ hn'.image τ
  have h₃ := ha _ ((Set.image_mono hs).trans he.subset) (hn.image τ) h₂
  rw [← he'] at h₃
  obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,he⟩ := h₃
  exact ⟨i,hi,j,hj,(h.edges ..).mpr he⟩

structure Slots (S : Set (Fin m)) (τ : Fin k → Fin m) : Prop where
  inj : Function.Injective τ
  covers : τ '' Set.univ = S

theorem Packed.slots {S : Set (Fin m)} {f : Fin m → Fin m} (hp : Packed S f)
    (hk : k ≤ m) (he : k = S.ncard) : Slots S (f ∘ Fin.castLE hk) := by
  have hs : (f ∘ Fin.castLE hk) '' Set.univ = S := by
    ext x
    constructor
    · rintro ⟨i,_,rfl⟩
      exact hp.valid _ (he ▸ i.isLt)
    · intro hx
      obtain ⟨i,hi,rfl⟩ := hp.onto _ hx
      exact ⟨⟨i.val,by omega⟩,trivial,rfl⟩
  have hc := (Set.ncard_image_iff (s := Set.univ) (f := f ∘ Fin.castLE hk)).mp
    (show ((f ∘ Fin.castLE hk) '' Set.univ).ncard = Set.univ.ncard by rw [hs]; simp [he])
  exact ⟨fun _ _ h => hc trivial trivial h,hs⟩

variable {L : Set (Fin m)} {σ : Fin k → Fin m}

theorem Slots.cover (h : Slots L σ) : Covers σ (included L) := by
  intro i
  rw [mem_included,← h.covers,Set.image_univ]
  rfl

theorem Slots.nonempty (h : Slots L σ) (hl : L.Nonempty) : Nonempty (Fin k) := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨i,_⟩ := (h.cover _).mp ((mem_included ..).mpr hx)
  exact ⟨i⟩

theorem Slots.vacant {d : ℕ} {z : Fin d → K}
    (h : Slots L σ) (hl : L.Nonempty) (hz : Function.Injective z) (hd : 5 < d) :
    Vacant a C b L ↔ Vanishes (subL σ a) (subB σ C) (subR σ b) (Support.all k) 0 := by
  have := h.nonempty hl
  constructor
  · intro hv
    by_contra hh
    obtain ⟨c,hc⟩ := witness_grid hh hz hd
    have hw := (witness_iff (a := a) (B := C) (b := b) σ _).mpr hc
    exact hw.not_vanishes (h.cover.on _) 0 hv
  · intro hv
    by_contra hh
    obtain ⟨c,hc⟩ := h.cover.grid (show ¬Vanishes a C b (included L) 0 from hh) hz hd
    exact hc.not_vanishes (s := Support.all k) (by simp [Supported,Support.all]) 0 hv

theorem sub_local (σ : Fin k → Fin m) (hl : Local a C b (Support.all m)) :
    Local (subL σ a) (subB σ C) (subR σ b) (Support.all k) :=
  ⟨fun i _ => (sub_single σ i).mpr (hl.single _ rfl),
    fun i j _ _ _ => (sub_pair σ i j).mpr (hl.two rfl rfl)⟩

theorem sub_active (σ : Fin k → Fin m) (ha : Active a b (Support.all m)) :
    Active (subL σ a) (subR σ b) (Support.all k) := fun i _ => ha (σ i) rfl

theorem sub_system (σ : Fin k → Fin m) (hl : Local a C b (Support.all m))
    (ha : Active a b (Support.all m)) :
    Restricts (system hl ha) (system (sub_local σ hl) (sub_active σ ha)) σ :=
  ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

end Rank2.Internal.Cut

