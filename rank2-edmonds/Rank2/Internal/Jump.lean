import Rank2.Internal.Saving

/-! A local jump preserving every color on four designated sites.
The field size hypothesis is independent of the total number of sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Transfer Pencil
open Bridge (spike)

variable {m d : ℕ} {K : Type} [Field K] {W Z : Cells m K}
    {A C S : Mid m K} {i j p q k r : Fin m} {u t h : K}
    {V U : Set (Fin m)} {ρ : Fin m → K} {f : Fin 4 → Fin m}

def threshold : ℕ := 8 + Fintype.card (Fin 4 × Fin 4)*Flash.nTests

def Rich (K : Type) := ∃ z : Fin threshold → K, Function.Injective z

omit [Field K] in
theorem rich {z : Fin d → K} (hz : Function.Injective z) (hd : threshold ≤ d) : Rich K :=
  ⟨z ∘ Fin.castLE hd,hz.comp (Fin.castLE_injective hd)⟩

omit [Field K] in
theorem Rich.many (hm : Rich K) : Many K := by
  obtain ⟨z,hz⟩ := hm
  exact Star.many hz (Nat.le_add_right 8 _)

structure Sound (W : Cells m K) (U : Set (Fin m)) : Prop where
  proper : ∀ i ∈ U, ∀ j ∈ U, Proper (W i j) (W j i)
  scalar : ∀ i ∈ U, Pure (W i i)

structure Jump (W Z : Cells m K) (r : Fin m) (t : K) (U : Set (Fin m)) : Prop where
  pos : t ≠ 0
  in_unit : ∀ i ∈ U, IsUnit (tilt t (W i r))
  out_unit : ∀ i ∈ U, IsUnit (tilt t (W r i))
  step : ∀ i ∈ U, ∀ j ∈ U, Step W Z r t i j
  forward : ∀ i ∈ U, ∀ j ∈ U, ∀ v, Color W v i j → Color Z v i j
  proper : ∀ i ∈ U, ∀ j ∈ U, Proper (Z i j) (Z j i)

theorem Rich.save [DecidableEq K] (hm : Rich K)
    (A C : Mid m K) (ρ : Fin m → K) (k r : Fin m) (f : Fin 4 → Fin m) :
    ∃ t, Valid A C ρ r t ∧ t ≠ 0 ∧
      ∀ i ∈ Set.range f, ∀ j ∈ Set.range f, Saved A k (places r i j i j) 0 1 t := by
  have hg := Guard.every
    (a := fun l : Fin 4 × Fin 4 => Saved A k (places r (f l.1) (f l.2) (f l.1) (f l.2)) 0 1)
    (fun _ => saving _ _ _ _ _)
  have hp := ((admissible A C ρ r).band (skip 0)).band hg
  obtain ⟨z,hz⟩ := hm
  obtain ⟨l,⟨hv,ht⟩,he⟩ := hp.choose hz
    (Nat.add_lt_add_right (show 4+1 < 8 by decide) _)
  refine ⟨z l,hv,ht,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact he (i,j)

theorem Solid.jump (hm : Rich K) (h : Solid A C ρ k V)
    (hr : r ∈ V) (hl : Live A k r) (hf : Set.range f ⊆ V)
    (hg : ∀ i ∈ Set.range f, Live A k i) :
    ∃ t : K, ∃ B D : Mid m K, Solid B D ρ k V ∧
      (∀ i ∈ Set.range f, Live B k i) ∧ Jump (face A k) (face B k) r t (Set.range f) := by
  classical
  obtain ⟨s,hv,hs,he⟩ := hm.save A C ρ k r f
  have ha := h.align hm.many hr hl
  have h' := of_regular hv.1
  have hs' : Resolves A (scales (spike r (1*(s-0)))) (res A (scales (spike r s))) := by
    simpa only [sub_zero,one_mul] using h'
  have hb := h.shift (inside_spike hr s) (of_regular hv.2) h'
  have hc (i) (hi : i ∈ Set.range f) := (he i hi i hi).first ha hs' (hg i hi)
  refine ⟨liftAmt A k r s,_,_,hb,hc,ha.pos hv.1 hs,?_,?_,?_,?_,?_⟩
  · exact fun i hi => ha.in_unit (hg _ hi) h' (hc _ hi)
  · exact fun i hi => ha.out_unit (hg _ hi) h' (hc _ hi)
  · exact fun i hi j hj => ha.step (hg _ hi) (hg _ hj) h' (hc _ hi) (hc _ hj)
  · intro i hi j hj v
    exact ((he i hi j hj).transfer ha hs' (hg _ hi) (hg _ hj) (hg _ hi) (hg _ hj)).color
      (h.pair hm.many (hf hi) (hf hj) (hg _ hi) (hg _ hj))
  · exact fun i hi j hj => hb.pair hm.many (hf hi) (hf hj) (hc _ hi) (hc _ hj)

theorem quad {P : Fin m → Prop} (hi : P i) (hj : P j) (hp : P p) (hq : P q) :
    ∀ a ∈ Set.range (![i,j,p,q] : Fin 4 → Fin m), P a := by
  rintro _ ⟨l,rfl⟩
  fin_cases l
  · exact hi
  · exact hj
  · exact hp
  · exact hq

theorem Solid.noWedge (hm : Rich K) (h : Solid A C ρ k V)
    (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V)
    (li : Live A k i) (lj : Live A k j) (lp : Live A k p) (v : Bool) :
    ¬ Wedge (face A k) v i j p := by
  intro hw
  let f : Fin 4 → Fin m := ![i,p,i,p]
  have hf : Set.range f ⊆ V := fun {a} => quad (P := (· ∈ V)) hi hp hi hp a
  obtain ⟨t,B,D,_,_,hz⟩ := h.jump hm hj lj hf (quad li lp li lp)
  have h₁ : i ∈ Set.range f := ⟨0,rfl⟩
  have h₂ : p ∈ Set.range f := ⟨1,rfl⟩
  exact hw.push (h.pair hm.many hi hj li lj) (h.pair hm.many hi hp li lp) hz.pos
    (hz.step i h₁ p h₂) (hz.step p h₂ i h₁) (hz.forward _ h₁ _ h₂ _ hw.2.1)
    (hz.proper _ h₁ _ h₂)

end Rank2.Internal.Star
