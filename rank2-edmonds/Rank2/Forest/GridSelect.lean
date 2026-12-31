import Rank2.Forest.GridRoots

/-! Reading a live projection. A singleton live set yields an actual
ground-field third value. If the trace is 1 in characteristic two,
neither component was discarded. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Extension Pencil

variable {K L : Type} [Field K] [Field L] {α : K} {r : L}
    {E : Sq (Fin 2) K} {f : K →+* L} {m n p : ℕ} {full : Bool}
    {a : Data n p m K} {y : Triple.Reply n p m}

theorem copy_two (f : K →+* L) (h : (1:K)+1 = 0) : (1:L)+1 = 0 := by
  simpa only [map_add,map_one,map_zero] using congrArg f h

theorem classify (h : (1:K)+1 = 0) (hr : Root r)
    (he : (splitting f (basis r) (invertible r)).Valid E) :
    let s := splitting f (basis r) (invertible r)
    (selector E = 1 ∧ ∀ i, s.Live E i) ∨
      (selector E ≠ 1 ∧ ∃ i, s.Live E i ∧ f (selector E) = roots r i) := by
  let s := splitting f (basis r) (invertible r)
  have hL := copy_two f h
  have ht := selector_map f hL hr E
  change f (selector E) = r * s.φ E 0 0 + (r+1) * s.φ E 1 1 at ht
  have h₀ (i : Fin 2) (hi : s.Live E i) : s.φ E i i = 1 := by simpa using hi i
  have h₁ (i : Fin 2) (hi : s.Gone E i) : s.φ E i i = 0 := hi i
  rcases he.2 0 with hu|hu <;> rcases he.2 1 with hv|hv
  · rw [h₀ 0 hu,h₀ 1 hv,mul_one,mul_one,← add_assoc,twice hL,zero_add] at ht
    exact .inl ⟨f.injective (ht.trans (map_one _).symm),fun i => by fin_cases i <;> assumption⟩
  · rw [h₀ 0 hu,h₁ 1 hv,mul_one,mul_zero,add_zero] at ht
    exact .inr ⟨fun e => hr.third.2 (by rw [← ht,e,map_one]),0,hu,ht⟩
  · rw [h₁ 0 hu,h₀ 1 hv,mul_one,mul_zero,zero_add] at ht
    exact .inr ⟨fun e => (hr.other hL).third.2 (by rw [← ht,e,map_one]),1,hv,ht⟩
  · obtain ⟨i,hi⟩ := he.ex
    fin_cases i
    · exact (hi.not_gone hu).elim
    · exact (hi.not_gone hv).elim

def Canonical (full : Bool) (a : Data n p m K) (y : Triple.Reply n p m) (α : K) :=
  Primal.Indices full a y.1 ∧ ((Third α ∧ Valid full a α y) ∨
    (α = 1 ∧ (1:K)+1 = 0 ∧ ∀ (L : Type) [Field L] (f : K →+* L) (r : L),
      Root r → Valid full (extend f a) r y))

theorem Third.of_map (h : Third (f α)) : Third α :=
  ⟨fun e => h.1 (by rw [e,map_zero]),fun e => h.2 (by rw [e,map_one])⟩

theorem canonical_of_splits (h : (1:K)+1 = 0)
    (hs : ∀ (L : Type) [Field L] (f : K →+* L) (r : L), Root r →
      (selector E = 1 ∧ Valid full (extend f a) r y) ∨
        (Third (f (selector E)) ∧ Valid full (extend f a) (f (selector E)) y)) :
    Canonical full a y (selector E) := by
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨r,hr⟩ := root_exists (AlgebraicClosure K)
  rcases hs _ f r hr with ⟨he,hv⟩|⟨ht,hv⟩
  · refine ⟨Primal.recorded_extend.mp hv.1,Or.inr ⟨he,h,?_⟩⟩
    intro L _ g z hz
    rcases hs L g z hz with ⟨_,hw⟩|⟨hc,_⟩
    · exact hw
    · exact (hc.2 (by rw [he,map_one])).elim
  · exact ⟨hv.descend.1,Or.inl ⟨ht.of_map,hv.descend⟩⟩

end Rank2.Triple
