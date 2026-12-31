import Rank2.Internal.SpinMask

/-! The two-pass search for centers is performed for each candidate
class address. Old representatives are preferred over all other
vertices. An unrelated address has no obligation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut Frag
open Bag (Graph Live)

abbrev Census (m : ℕ) := Both (Track m) (Both (Mask m) (Mask m))

variable {m n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {h f : Fin m → Fin m} {τ : Fin n → Fin m} {E : Fin m → Fin m → Prop}

def census (E : Fin m → Fin m → Prop) (h : Fin m → Fin m) (τ : Fin n → Fin m) :
    Census m K := (h,included (Set.range τ),active E h)

def eligible (i : Fin m) (p : Code (Census m) (Mask m)) (j : Fin m) : Code (Census m) Flag :=
  both (.seq (.pair (.atIdx .fst j) (.addr i)) (Bridge.Scene.same m)) (.atIdx p j)

def replaceBy (i : Fin m) : SelectV (Census m) m :=
  seek (eligible i (.seq .snd .fst)) .addr (seek (eligible i (.seq .snd .snd)) .addr (.addr i))

def holders (m : ℕ) : Code (Census m) (Track m) := .tab replaceBy

def Holder (E : Fin m → Fin m → Prop) (h : Fin m → Fin m) (τ : Fin n → Fin m) (i j : Fin m) :=
  (i ∈ Set.range h → h j = i ∧ Live E h j) ∧ ∀ k, h (τ k) = i → j = τ k

theorem eligible_ok {p : Code (Census m) (Mask m)} {S : Set (Fin m)}
    (hp : Cost g p (census E h τ) (included S) 0 0) (i j : Fin m) :
    Tests g (eligible i p j) (census E h τ) (h j = i ∧ j ∈ S) 19 12 := by
  have hh := Cost.fst (D := Both (Mask m) (Mask m)) (low_track g h)
    (included (Set.range τ),active E h)
  exact (Tests.equal (hh.get j) (Cost.addr g _ i)).both (at_mask hp j)

theorem replaceBy_ok (g : Gauge K) (hg : Graph E) (hi : Function.Injective (h ∘ τ))
    (ht : Naji.Prime (Bag.induce E τ)) (i : Fin m) :
    Yields g (replaceBy i) (census E h τ) (Holder E h τ i) (m*20+(m*20+1)) 12 := by
  have hp := Peek.snd (A := Track m) (B := Both (Mask m) (Mask m))
    g h (included (Set.range τ),active E h)
  have h₁ := eligible_ok (E := E) (τ := τ) (h := h) (hp.left.cost (low_mask g (Set.range τ))) i
  have h₂ := eligible_ok (E := E) (τ := τ) (h := h)
    (hp.right.cost (low_mask g {x | Live E h x})) i
  have he : Fintype.card (Fin m) * (19+1) = m*20 := by rw [Fintype.card_fin]
  rw [←he]
  refine Yields.seek h₁ ?_ (fun no => Yields.seek h₂ ?_ ?_)
  · rintro j ⟨hj,k,rfl⟩
    refine ⟨_,(Cost.addr ..).weaken (Nat.le_add_left ..) (by decide),
      fun _ => ⟨hj,live_old hi ht k⟩,fun l hl => ?_⟩
    exact congrArg τ (hi (hj.trans hl.symm))
  · rintro j ⟨hj,hv⟩
    exact ⟨_,(Cost.addr ..).weaken le_rfl (by decide),fun _ => ⟨hj,hv⟩,
      fun l hl => (no (τ l) ⟨hl,l,rfl⟩).elim⟩
  · intro none
    refine ⟨_,(Cost.addr ..).weaken le_rfl (by decide),?_,
      fun l hl => (no (τ l) ⟨hl,l,rfl⟩).elim⟩
    rintro ⟨x,hx⟩
    obtain ⟨j,hj,hv⟩ := old_exit hg hi ht x
    exact (none j ⟨hj.trans hx,hv⟩).elim

def holdersW (m : ℕ) := m*(m*20+(m*20+1)+2)

theorem holders_ok (g : Gauge K) (hg : Graph E) (hi : Function.Injective (h ∘ τ))
    (ht : Naji.Prime (Bag.induce E τ)) :
    Yields g (holders m) (census E h τ) (fun f => Reset E h f τ) (holdersW m) 12 := by
  have hc := replaceBy_ok g hg hi ht
  unfold Yields at hc
  choose f hf ht using hc
  exact ⟨_,tab_track hf,fun i => ((ht _).1 ⟨i,rfl⟩).1,
    fun i => ((ht _).1 ⟨i,rfl⟩).2,fun i => (ht _).2 i rfl⟩

def recode (m : ℕ) : Code (Both (Census m) (Track m)) (Track m) :=
  .tab fun i => .read .snd (.atIdx (.seq .fst .fst) i)

theorem recode_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (h f : Fin m → Fin m)
    (τ : Fin n → Fin m) :
    Cost g (recode m) (census E h τ,f) (f ∘ h) (m*5) 0 := by
  have hh := (Peek.fst (A := Census m) (B := Track m) g (census E h τ) f).left.cost (low_track g h)
  have hf := Cost.snd (A := Census m) (census E h τ) (low_track g f)
  exact tab_track (fun i => hf.read (hh.get i))

def center (m : ℕ) : Code (Census m) (Track m) :=
  .keep (holders m) (recode m)

theorem center_ok (g : Gauge K) (hg : Graph E) (hi : Function.Injective (h ∘ τ))
    (ht : Naji.Prime (Bag.induce E τ)) :
    ∃ f, Reset E h f τ ∧ Cost g (center m) (census E h τ) (f ∘ h) (holdersW m+m*5) 12 := by
  obtain ⟨f,hf,he⟩ := holders_ok g hg hi ht
  exact ⟨f,he,hf.keep (recode_ok g E h f τ)⟩

end Rank2.Internal.Sack.Spin

