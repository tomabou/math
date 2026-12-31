import Rank2.Forest.ExposureSlices

/-! Pad the retained observations to a fixed size. The same
avoidance routine serves every branch of this input shape. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}

variable {J : Finset (Fin 6)} {l : Fin 6} {s : K}

theorem enumerate {A : Type} (a₀ : A) (T : Finset A) (n : ℕ) (h : T.card ≤ n) :
    ∃ f : Fin n → A, ∀ i ∈ T, ∃ j, f j = i := by
  let e := Fintype.equivFin ↥T
  have h' : Fintype.card ↥T ≤ n := by simpa using h
  let φ := Fin.castLE h' ∘ e
  have hi : Function.Injective φ := (Fin.castLE_injective h').comp e.injective
  refine ⟨Function.extend φ (fun p : ↥T => p.val) (fun _ => a₀),?_⟩
  intro i hi'
  exact ⟨φ ⟨i,hi'⟩,hi.extend_apply _ _ _⟩

def labels (G : Roads m) (S : Schedule m) (hs : S.card ≤ 16*m) (x : Fin m) :
    Fin (19*m) → Tag m :=
  (enumerate (.edge x x) (guardList G S) _ (guardList_size G S hs)).choose

theorem labels_all (G : Roads m) (S : Schedule m) (hs : S.card ≤ 16*m) (x : Fin m) :
    ∀ p ∈ guardList G S, ∃ j, labels G S hs x j = p :=
  (enumerate (.edge x x) (guardList G S) _ (guardList_size G S hs)).choose_spec

abbrev Key (m : ℕ) := (Fin (19*m) ⊕ Pattern 6) × Slot 6

def count (m : ℕ) := Fintype.card (Key m)

def key (G : Roads m) (S : Schedule m) (hs : S.card ≤ 16*m) (σ : Fin 6 → Fin m)
    (J : Finset (Fin 6)) (l : Fin 6) : Key m → Slice m
  | (.inl p,s) => ⟨(labels G S hs (σ l) p).aug (σ l),∅,
      (fun _ => ⟨0,Nat.succ_pos _⟩),5,s⟩
  | (.inr θ,s) => ⟨σ,J,θ,l,s⟩

def plan (G : Roads m) (S : Schedule m) (hs : S.card ≤ 16*m) (σ : Fin 6 → Fin m)
    (J : Finset (Fin 6)) (l : Fin 6) (p : Fin (count m)) :=
  key G S hs σ J l ((Fintype.equivFin (Key m)).symm p)

theorem keys (hs : S.card ≤ 16*m) (z' : Samples → K)
    (he : ∀ p : Fin (count m), (∃ t, Fast.value ((plan G S hs σ J l p).poly M z') t ≠ 0) →
      Fast.value ((plan G S hs σ J l p).poly M z') s ≠ 0) :
    ∀ p : Key m, ∀ t, (key G S hs σ J l p).atValue M z' t ≠ 0 →
      (key G S hs σ J l p).atValue M z' s ≠ 0 := by
  intro p t ht
  have hh := he ((Fintype.equivFin (Key m)) p)
  simp only [plan,Equiv.symm_apply_apply,Slice.value] at hh
  exact hh ⟨t,ht⟩

theorem chosen (hs : S.card ≤ 16*m) (z' : Samples → K)
    (he : ∀ p : Fin (count m), (∃ t, Fast.value ((plan G S hs σ J l p).poly M z') t ≠ 0) →
      Fast.value ((plan G S hs σ J l p).poly M z') s ≠ 0) :
    Chosen G S M σ J z' l s := by
  have hh := keys hs z' he
  constructor
  · intro p hp f
    obtain ⟨j,rfl⟩ := labels_all G S hs (σ l) p hp
    have hg : ∀ θ, mesh ∅ z' θ = 0 := by
      intro θ; ext i; simp [mesh]
    simpa only [Slice.atValue,key,hg,Bridge.spike,guardTest] using hh (.inl j,f) 0
  exact fun f θ t => hh (.inr θ,f) t

end Rank2.Expose.Device

