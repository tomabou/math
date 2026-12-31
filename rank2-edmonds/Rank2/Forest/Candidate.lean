import Rank2.Forest.Bunch
import Rank2.Forest.Retries

/-!
# Retry invariant
The permanent list includes the original requirements and all old
guards. New signals are appended, with both sites of their supplying
link included in the enlarged support.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Duo Charge
open scoped Classical

variable {m d s h b : ℕ} {H J K T : Type} [Field K] {F : Atlas m H}
    {P Q : Palette m J T K} {c : J} {W : Support m} {i : H}
    {f : Report m H} {x y t : Fin m → K} {D : Deck m H}
    {g : Gauge K} {z : Fin d → K} {l : List (Test (Key m J T))}

structure Legal (F : Atlas m H) (W : Support m) (D : Deck m H) (s : ℕ) : Prop where
  inside : Inside D.scope F.active
  starts : Inside W D.scope
  mass : D.mass ≤ s
  valid : ∀ e ∈ D.extra, F.selected e.1 = true ∧ F.set e.1 e.2.i = true ∧
    F.set e.1 e.2.j = false ∧ F.active e.2.j = true ∧ D.scope e.2.i = true

theorem Legal.width (ha : Legal F W D s) : count D.scope ≤ s := by
  have he := ha.mass
  unfold Deck.mass at he
  omega

theorem Legal.length (ha : Legal F W D s) : D.extra.length ≤ s := by
  have he := ha.mass
  unfold Deck.mass at he
  omega

theorem Legal.registered (ha : Legal F W D s) (hi : i ∈ D.records) :
    F.selected i = true ∧ ¬Apart (F.set i) D.scope := by
  obtain ⟨⟨j,u⟩,hu,hv⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  change j = i at hv
  subst j
  obtain ⟨hs,hm,_,_,hn⟩ := ha.valid _ hu
  exact ⟨hs,fun he => by rw [he _ hm] at hn; contradiction⟩

structure Preserve (F : Atlas m H) (c : J) (P : Palette m J T K)
    (l : List (Test (Key m J T))) : Prop where
  cover : Covers F
  start : Standing F c P
  all : ∀ Q : Palette m J T K, Clear Q.read l → Standing F c Q

structure Current (F : Atlas m H) (c : J) (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (P : Palette m J T K) (x : Fin m → K) (W : Support m)
    (l : List (Test (Key m J T))) (s : ℕ) (D : Deck m H) (y : Fin m → K) : Prop where
  deck : Legal F W D s
  offer : Offer g h P x D.scope (D.rules c l) y
  fresh : Chosen D.scope z y

theorem Current.clear (hu : Current F c g h z P x W l s D y) (ha : Aligned P x Q y) :
    Clear Q.read l := (clear_append.mp (hu.offer.clear ha)).1

theorem Current.stand (hu : Current F c g h z P x W l s D y) (hv : Preserve F c P l)
    (ha : Aligned P x Q y) : Standing F c Q := hv.all Q (hu.clear ha)

theorem Current.offers (hu : Current F c g h z P x W l s D y) (hb : h ≤ b) :
    Offer g b P x D.scope (D.rules c l) y :=
  ⟨fun i => (hu.offer.bounded i).trans hb,hu.offer.scope,hu.offer.endpoint⟩

theorem Current.exposed (hu : Current F c g h z P x W l s D y) (ha : Aligned P x Q y)
    {e : H × Signal m} (he : e ∈ D.extra) :
    (Signal.rule c e.2).value Q.read ≠ 0 :=
  hu.offer.clear ha _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))

variable [Fintype H] [Online.Address H] {G : Bunch f} {u : ↥G.keep → Signal m}

theorem Legal.grow (hd : Legal F W D s) (hF : Covers F)
    (hf : ∀ i, Lists F D.scope c P Q i (f i)) (hs : G.keep.card = s)
    (hu : ∀ i, Signal.valid (G.node D.scope) i (u i)) :
    Legal F W (D.add G u) (4*s) := by
  let N := G.node D.scope
  refine ⟨G.active hF hd.inside hf,hd.starts.trans N.ax,?_,?_⟩
  · have := D.add_mass G u
    have := hd.mass
    omega
  · intro e he
    rcases List.mem_append.mp he with h|h
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hd.valid e h
      exact ⟨h₁,h₂,h₃,h₄,N.ax _ h₅⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      have hh := G.listed hf j
      have ha := hu j
      have he : F.set j.val (u j).j = false := by
        exact hh.1.2.symm _ ha.2
      exact ⟨hh.1.1,Link.inside hh.2.1 _ ha.1,he,hd.inside _ ha.2,N.inc j _ ha.1⟩

theorem Current.grow (hu : Current F c g h z P x W l s D y) (hv : Preserve F c P l)
    (hf : ∀ i, Lists F D.scope c P Q i (f i)) (hs : G.keep.card = s)
    (hr : ∀ i, Signal.valid (G.node D.scope) i (u i)) {L : Capacity}
    (hx : Stage.Bounded g h x) (hz : Stage.Bounded g h z)
    (hk : Blended g L z P x (G.node D.scope).area (D.rules c l ++ ruleList c u) t) :
    Current F c g h z P x W l (4*s) (D.add G u) t := by
  refine ⟨hu.deck.grow hv.cover hf hs hr,?_,hk.2⟩
  rw [Deck.add_rules]
  have ht : Stage.Bounded g h t := by
    simpa only [max_self] using Chosen.bounded hk.1.scope hk.2 hz hx
  exact ⟨ht,hk.1.scope,hk.1.endpoint⟩

structure Accepted (F : Atlas m H) (c : J) (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (P : Palette m J T K) (x : Fin m → K) (W : Support m)
    (l : List (Test (Key m J T))) (s : ℕ) (D : Deck m H)
    (changes : Finset H) (y : Fin m → K) : Prop extends
    Current F c g h z P x W l s D y where
  few : changes.card ≤ 2*s
  touched : touched F D.scope ⊆ changes
  same : ∀ Q, Aligned P x Q y → ∀ i, F.selected i = true → i ∉ changes →
    Similar (F.tree i) P.C Q.C (probe P c) (probe Q c)

theorem Current.accept (hu : Current F c g h z P x W l s D y) (hv : Preserve F c P l)
    (ha : Aligned P x Q y) (hf : ∀ i, Lists F D.scope c P Q i (f i))
    (hs : (varied f).card < s) :
    Accepted F c g h z P x W l s D (touched F D.scope ∪ varied f) y := by
  refine ⟨hu,(Finset.card_union_le ..).trans ?_,Finset.subset_union_left,?_⟩
  · have he := (touched_le hv.cover D.scope).trans hu.deck.width
    omega
  · intro R he
    rw [←ha.unique he]
    exact fun _ => unchanged hf

end Rank2.Forest.Retry
