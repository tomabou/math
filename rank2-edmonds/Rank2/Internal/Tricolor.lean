import Rank2.Internal.Spread

/-! A short form of Gallai's three-color argument. Loops are allowed,
since they do not affect connectivity or the separation argument. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {I : Type} {P Q R : I → I → Prop} {V S U : Set I} {i j k v : I}

def Mirror (P : I → I → Prop) (V : Set I) :=
  ∀ i ∈ V, ∀ j ∈ V, P i j → P j i

def Avoid (P Q : I → I → Prop) (V : Set I) :=
  ∀ i ∈ V, ∀ j ∈ V, P i j → ¬Q i j

structure Tricolor (P Q R : I → I → Prop) (V : Set I) : Prop where
  p : Mirror P V
  q : Mirror Q V
  r : Mirror R V
  pq : Avoid P Q V
  qr : Avoid Q R V
  rp : Avoid R P V
  total : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → P i j ∨ Q i j ∨ R i j
  triangle : ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, P i j → Q j k → ¬ R k i

namespace Tricolor

theorem turn (h : Tricolor P Q R V) : Tricolor Q R P V where
  p := h.q
  q := h.r
  r := h.p
  pq := h.qr
  qr := h.rp
  rp := h.pq
  total := fun _ hi _ hj he => by have := h.total _ hi _ hj he; tauto
  triangle := fun _ hi _ hj _ hk hp hq hr => h.triangle _ hk _ hi _ hj hr hp hq

theorem swap (h : Tricolor P Q R V) : Tricolor Q P R V where
  p := h.q
  q := h.p
  r := h.r
  pq := fun _ hi _ hj hq hp => h.pq _ hi _ hj hp hq
  qr := fun _ hi _ hj hp hr => h.rp _ hi _ hj hr hp
  rp := fun _ hi _ hj hr hq => h.qr _ hi _ hj hq hr
  total := fun _ hi _ hj he => by have := h.total _ hi _ hj he; tauto
  triangle := fun _ hi _ hj _ hk hq hp hr =>
    h.triangle _ hk _ hj _ hi (h.p _ hj _ hk hp) (h.q _ hi _ hj hq) (h.r _ hk _ hi hr)

theorem mono (h : Tricolor P Q R V) (hs : S ⊆ V) : Tricolor P Q R S where
  p := fun _ hi _ hj => h.p _ (hs hi) _ (hs hj)
  q := fun _ hi _ hj => h.q _ (hs hi) _ (hs hj)
  r := fun _ hi _ hj => h.r _ (hs hi) _ (hs hj)
  pq := fun _ hi _ hj => h.pq _ (hs hi) _ (hs hj)
  qr := fun _ hi _ hj => h.qr _ (hs hi) _ (hs hj)
  rp := fun _ hi _ hj => h.rp _ (hs hi) _ (hs hj)
  total := fun _ hi _ hj => h.total _ (hs hi) _ (hs hj)
  triangle := fun _ hi _ hj _ hk => h.triangle _ (hs hi) _ (hs hj) _ (hs hk)

theorem force (h : Tricolor P Q R V) (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V)
    (hp : P i j) (hr : R j k) (hn : ¬ R i k) : P i k := by
  have he : i ≠ k := by
    rintro rfl
    exact h.rp _ hi _ hj (h.r _ hj _ hi hr) hp
  refine ((h.total _ hi _ hk he).resolve_right ?_)
  rintro (hq|hr')
  · exact h.triangle _ hj _ hi _ hk (h.p _ hi _ hj hp) hq (h.r _ hj _ hk hr)
  · exact hn hr'

theorem separate (h : Tricolor P Q R V) (hs : S ⊆ V) (he : Stable R V S)
    (hi : i ∈ S) (hj : j ∈ V \ S) (hk : k ∈ V \ S) (hp : P i j) (hr : R j k) :
    P i k :=
  h.force (hs hi) hj.1 hk.1 hp hr (he.outside hi hk)

theorem lift (h : Tricolor P Q R (insert v U)) (hv : v ∉ U) (hr : Spread R (insert v U))
    (hs : S ⊆ U) (he : Stable R U S) (hi : i ∈ S) (hj : j ∈ U \ S) (hp : P v i) : P i j := by
  let g := h.mono (Set.subset_insert v U)
  have hn : i ≠ j := fun e => hj.2 (e ▸ hi)
  rcases g.total _ (hs hi) _ hj.1 hn with hh|hh|hh
  · exact hh
  · let T := {x | x ∈ U \ S ∧ Q i x}
    have ht : T ⊆ insert v U := fun _ hx => .inr hx.1.1
    have hv' : v ∉ T := fun hx => hv hx.1.1
    have ha : Stable R (insert v U) T := by
      rintro x hx y (rfl|hy) hr'
      · exact (h.triangle _ (.inl rfl) _ (.inr (hs hi)) _ (.inr hx.1.1) hp hx.2 hr').elim
      have hy' := he.diff hs g.r x hx.1 y hy hr'
      exact ⟨hy',g.swap.separate hs he hi hx.1 hy' hx.2 hr'⟩
    exact (hv' (by rw [hr T ht ⟨j,hj,hh⟩ ha]; exact .inl rfl)).elim
  · exact (he.outside hi hj hh).elim

theorem links (h : Tricolor P Q R (insert v U)) (hv : v ∉ U) (hr : Spread R (insert v U))
    (hi : i ∈ U) (hj : j ∈ U) (hp : P v i) (hq : Q v j)
    (hs : S ⊆ U) (he : Stable R U S) (hi' : i ∈ S) : j ∈ S := by
  by_contra hj'
  let g := h.mono (Set.subset_insert v U)
  have hx := h.lift hv hr hs he hi' ⟨hj,hj'⟩ hp
  have hy := h.swap.lift hv hr Set.sdiff_subset (he.diff hs g.r) ⟨hj,hj'⟩
    (show i ∈ U \ (U \ S) from ⟨hi,fun hh => hh.2 hi'⟩) hq
  exact g.pq _ hi _ hj hx (g.q _ hj _ hi hy)

theorem deletion (h : Tricolor P Q R (insert v U)) (hv : v ∉ U)
    (hp : Spread P (insert v U)) (hq : Spread Q (insert v U)) (hr : Spread R (insert v U))
    (hu : (insert v U).Nontrivial) : Spread R U := by
  obtain ⟨i,hi,hi',hp'⟩ := hp.neighbor (Set.mem_insert v U) hu
  obtain ⟨j,hj,hj',hq'⟩ := hq.neighbor (Set.mem_insert v U) hu
  have ha : i ∈ U := (Set.mem_insert_iff.mp hi).resolve_left hi'
  have hb : j ∈ U := (Set.mem_insert_iff.mp hj).resolve_left hj'
  let g := h.mono (Set.subset_insert v U)
  have all (S : Set I) (hs : S ⊆ U) (he : Stable R U S) (hi' : i ∈ S) : S = U := by
    have hj' := h.links hv hr ha hb hp' hq' hs he hi'
    apply Set.Subset.antisymm hs
    intro x hx
    by_contra hn
    have hx' : x ∈ U \ S := ⟨hx,hn⟩
    have hi₀ := h.lift hv hr hs he hi' hx' hp'
    have hj₀ := h.swap.lift hv hr hs he hj' hx' hq'
    let T := {y | y ∈ S ∧ P x y}
    have ht : T ⊆ U := fun _ hy => hs hy.1
    have he' : Stable R U T := by
      intro y hy z hz hr'
      have hz' := he _ hy.1 _ hz hr'
      exact ⟨hz',g.force hx (hs hy.1) hz hy.2 hr'
        (fun hr'' => he.outside hz' hx' (g.r _ hx _ hz hr''))⟩
    have ht' := h.links hv hr ha hb hp' hq' ht he' ⟨hi',g.p _ ha _ hx hi₀⟩
    exact g.pq _ hb _ hx (g.p _ hx _ hb ht'.2) hj₀
  rintro S hs ⟨x,hx⟩ he
  by_cases hi' : i ∈ S
  · exact all S hs he hi'
  have he' := all _ Set.sdiff_subset (he.diff hs g.r) ⟨ha,hi'⟩
  have he'' : x ∈ U \ S := he'.symm ▸ hs hx
  exact (he''.2 hx).elim

end Tricolor
end Rank2.Internal.Star
