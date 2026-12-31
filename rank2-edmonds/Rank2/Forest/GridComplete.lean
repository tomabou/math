import Rank2.Forest.GridPoint
import Rank2.Internal.ValueVerified

/-! A single program returning a three-value point, an inclusion-minimal
support, an actual maximal minor, and a specified monomial on that
support with its signed nonzero coefficient in the ground field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Pencil Code Run Polynomial Value

variable {n p m : ℕ} {K : Type} [Field K] [DecidableEq K] {ε : ℝ}
    {a : Data n p m K} {u : Auto n p m}
    {b₁ b₂ w₁ w₂ : ℕ} {P Q : ℕ[X]} {f : Value.Decoder n p m}

abbrev Packed (n p m : ℕ) := Both (Response n p m) Scalar
abbrev All (n p m : ℕ) := Code (Data n p m) (Both (Packed n p m) (Value.Term m))

def attach (u : Auto n p m) (f : Value.Decoder n p m) : All n p m :=
  .keep u (.pair .snd (.seq (.pair .fst (.seq .snd (.seq .fst .fst))) f))

def Exact (a : Data n p m K) (v : Both (Packed n p m) (Value.Term m) K) : Prop :=
  Canonical true a v.1.1 v.1.2 ∧ Certified a v.1.1.1 v.2.1 v.2.2

theorem attach_ok {g : K → ℕ} {v : Packed n p m K}
    (hv : Canonical true a v.1 v.2) (hu : Meets (u.run g a) v w₁ b₁)
    (hf : Finishes a v.1.1 (f.run g (a,v.1.1)) w₂ b₂) :
    Exact a ((attach u f).run g a).val ∧
    ((attach u f).run g a).work ≤ w₁+w₂ ∧
    ((attach u f).run g a).peak ≤ b₁+b₂ := by
  obtain ⟨d,c,hd,hf⟩ := hf
  have ht : Meets
      ((Code.snd : Code (Both (Data n p m) (Packed n p m)) _).run g (a,v))
      v 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs : Meets
      ((Code.pair .fst (.seq .snd (.seq .fst .fst)) :
        Code (Both (Data n p m) (Packed n p m)) (Exponent.Source n p m)).run g (a,v))
      (a,v.1.1) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h := keep_meets hu (pair_meets ht (seq_meets hs hf))
  refine ⟨?_,h.2.1.trans (by omega),h.2.2.trans (by omega)⟩
  rw [attach,h.1]
  exact ⟨hv,hd⟩

def Solves (q : All n p m) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let R := q.run (fun _ => 0) a
    Exact a R.val ∧ R.work ≤ w) ∧
  (∀ a : Data n p m ℚ, let R := q.run bits a
    Exact a R.val ∧ R.work ≤ w ∧ R.peak ≤ P.eval (inputLength a))

theorem attach_works (hu : AutoWorks true u w₁ P)
    (hf : Correct f w₂ Q) : Solves (attach u f) (w₁+w₂) (P+Q) := by
  constructor
  · intro K _ _ a
    obtain ⟨hv,hw⟩ := hu.1 K a
    obtain ⟨b,hb⟩ := hf.1 K hv.1
    have h := attach_ok (u := u) (f := f) (g := fun _ => 0) hv
      (show Meets _ _ w₁ (u.run (fun _ => 0) a).peak from ⟨rfl,hw,le_rfl⟩) hb
    exact ⟨h.1,h.2.1⟩
  · intro a
    obtain ⟨he,hv,hw,hb⟩ := hu.2 a
    have hc : Canonical true a (u.run bits a).val.1 (u.run bits a).val.2 := by
      rw [he]
      exact ⟨hv.1,Or.inl ⟨third_neg (by norm_num),hv⟩⟩
    simp only [eval_add]
    exact attach_ok (u := u) (f := f) (g := bits) hc
      ⟨rfl,hw,hb⟩ (hf.2 hv.1)

def Complete (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ),
    ∃ (q : All n p m) (w : ℕ), Solves q w P ∧
      (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(7/2+ε))

theorem assembled (he : 0 < ε) (hp : AutoSpeed true ε) (ht : Target ε)
    (hd : Value.Speed (9/4+ε)) : Complete ε := by
  obtain ⟨D,P,hD,hp⟩ := hp
  obtain ⟨A,Q,hA,ht⟩ := ht
  obtain ⟨G,B,hB,hd⟩ := hd
  obtain ⟨R,hR⟩ := decoded G Q
  have h : 0 < premium A B ε := by unfold premium Exponent.scale; positivity
  refine ⟨D + premium A B ε,P+R,by positivity,fun n p m => ?_⟩
  obtain ⟨u,w,hu,hw⟩ := hp n p m
  obtain ⟨q,v,hq,hv⟩ := ht (Exponent.side n m) (Exponent.side p m) m true
  have h₀ : 0 < Value.base n p m := by unfold Value.base extent; omega
  have h₁ : Fintype.card (Dim n m) ≤ Value.base n p m := by
    rw [Fintype.card_fin]
    unfold Value.base Exponent.side extent
    omega
  have h₂ : Fintype.card (Dim p m) ≤ Value.base n p m := by
    rw [Fintype.card_fin]
    unfold Value.base Exponent.side extent
    omega
  obtain ⟨d,t,hd,ht⟩ := hd _ h₀ _ _ h₁ h₂
  obtain ⟨f,hf⟩ := hR hq hd
  refine ⟨_,_,attach_works hu hf,?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add hw (rate he hA hv ht)


theorem complete (hε : 0 < ε) : Triple.Complete ε :=
  assembled hε (automatic true hε) (Rank2.edmonds hε) (Value.determinants hε)

end Rank2.Triple
