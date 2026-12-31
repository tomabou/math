import Rank2.Internal.ValueRate

/-! Returning rank, minimal variable set, row/column masks, realizing point,
exponent vector and the signed nonzero coefficient of that exact monomial
in one common deterministic program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Pencil Code Run Polynomial

variable {n p m k : ℕ} {K : Type} [Field K] [DecidableEq K] {ε : ℝ}
    {a : Data n p m K} {u : Primal.Proc n p m k}
    {b₁ b₂ w₁ w₂ : ℕ} {P Q : ℕ[X]} {f : Decoder n p m}

abbrev Result (n p m k : ℕ) := Both (Primal.Solution n p m k) (Term m)
abbrev Program (n p m k : ℕ) := Code (Data n p m) (Result n p m k)

def attach (u : Primal.Proc n p m k) (f : Decoder n p m) : Program n p m k :=
  .keep u (.pair .snd (.seq (.pair .fst (.seq .snd .fst)) f))

def Valid (a : Data n p m K) (v : Result n p m k K) : Prop :=
  Primal.Valid a v.1 ∧ Certified a v.1.1 v.2.1 v.2.2

theorem attach_ok {g : K → ℕ} {v : Primal.Solution n p m k K}
    (hv : Primal.Valid a v) (hu : Meets (u.run g a) v w₁ b₁)
    (hf : Finishes a v.1 (f.run g (a,v.1)) w₂ b₂) :
    Valid a ((attach u f).run g a).val ∧
    ((attach u f).run g a).work ≤ w₁+w₂ ∧
    ((attach u f).run g a).peak ≤ b₁+b₂ := by
  obtain ⟨d,c,hd,hf⟩ := hf
  have ht : Meets
      ((Code.snd : Code (Both (Data n p m) (Primal.Solution n p m k)) _).run g (a,v))
      v 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs : Meets
      ((Code.pair .fst (.seq .snd .fst) :
        Code (Both (Data n p m) (Primal.Solution n p m k)) (Exponent.Source n p m)).run g (a,v))
      (a,v.1) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h := keep_meets hu (pair_meets ht (seq_meets hs hf))
  refine ⟨?_,h.2.1.trans (by omega),h.2.2.trans (by omega)⟩
  rw [attach,h.1]
  exact ⟨hv,hd⟩

def Works (q : Program n p m k) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let R := q.run (fun _ => 0) a
    Valid a R.val ∧ R.work ≤ w) ∧
  (∀ a : Data n p m ℚ, let R := q.run bits a
    Valid a R.val ∧ R.work ≤ w ∧ R.peak ≤ P.eval (inputLength a))

theorem attach_works (hu : Primal.Works u w₁ P)
    (hf : Correct f w₂ Q) : Works (attach u f) (w₁+w₂) (P+Q) := by
  constructor
  · intro K _ _ a
    obtain ⟨hv,hw⟩ := hu.1 K a
    obtain ⟨b,hb⟩ := hf.1 K hv.1
    have h := attach_ok (u := u) (f := f) (g := fun _ => 0) hv
      (show Meets _ _ w₁ (u.run (fun _ => 0) a).peak from ⟨rfl,hw,le_rfl⟩) hb
    exact ⟨h.1,h.2.1⟩
  · intro a
    obtain ⟨hv,hw,hb⟩ := hu.2 a
    simp only [eval_add]
    exact attach_ok (u := u) (f := f) (g := bits) hv
      ⟨rfl,hw,hb⟩ (hf.2 hv.1)

def Complete (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ),
    ∃ (k : ℕ) (_ : 0 < k) (q : Program n p m k) (w : ℕ),
      Works q w P ∧ (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(7/2+ε))

theorem complete_of_speed (he : 0 < ε) (hp : Primal.Speed ε) (ht : Target ε)
    (hd : Speed (9/4+ε)) : Complete ε := by
  obtain ⟨D,P,hD,hp⟩ := hp
  obtain ⟨A,Q,hA,ht⟩ := ht
  obtain ⟨G,B,hB,hd⟩ := hd
  obtain ⟨R,hR⟩ := decoded G Q
  have h : 0 < premium A B ε := by unfold premium Exponent.scale; positivity
  refine ⟨D + premium A B ε,P+R,by positivity,fun n p m => ?_⟩
  obtain ⟨k,hk,u,w,hu,hw⟩ := hp n p m
  obtain ⟨q,v,hq,hv⟩ := ht (Exponent.side n m) (Exponent.side p m) m true
  have h₀ : 0 < base n p m := by unfold base extent; omega
  have h₁ : Fintype.card (Dim n m) ≤ base n p m := by
    rw [Fintype.card_fin]
    unfold base Exponent.side extent
    omega
  have h₂ : Fintype.card (Dim p m) ≤ base n p m := by
    rw [Fintype.card_fin]
    unfold base Exponent.side extent
    omega
  obtain ⟨d,t,hd,ht⟩ := hd _ h₀ _ _ h₁ h₂
  obtain ⟨f,hf⟩ := hR hq hd
  refine ⟨k,hk,_,_,attach_works hu hf,?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add hw (rate he hA hv ht)

end Rank2.Value
