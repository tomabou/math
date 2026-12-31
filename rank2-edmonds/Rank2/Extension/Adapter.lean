import Rank2.Extension.Programs
import Rank2.Extension.Split

/-! Correctness and work of a complete scalar implementation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {w : ℕ} {k : Kernels I}
  {A B C : Wire}
open Matrix Code

namespace Kernels

abbrev Binary (I : Type) := Machine I (Both Scalar Scalar) Scalar
abbrev InPair (I : Type) := Both (Block I) (Two I)

def plain (r : Code (Two I) (Block I)) : Binary I :=
  Code.pair .fst (.seq .snd r)

def quotient (k : Kernels I) : Binary I :=
  Code.keep (.seq (.pair .fst (.seq .snd .snd)) k.splitCode)
    (.pair (.seq .snd .fst)
      (call k.times (.seq .fst (.seq .snd .fst)) (.seq .snd (.seq .snd .snd))))

def probe (k : Kernels I) : Machine I Scalar Flag :=
  k.splitCode.seq (.pair .fst (.seq .snd .fst))

def bin (k : Kernels I) : Arith → Binary I
  | .add => plain (plusM I)
  | .sub => plain .minusM
  | .mul => plain k.times
  | .div => quotient k

def mkKit (k : Kernels I) : Kit I := ⟨numeral I,bin k,probe k⟩

omit [Fintype I] [DecidableEq I] in
theorem plain_eval {A B C : Sq I K} {r : Code (Two I) (Block I)}
    (hr : Eval r (A,B) C w) (E : Sq I K) : Eval (plain r) (E,A,B) (E,C) w := by
  have hh : Eval (Code.fst : Code (InPair I) _) (E,A,B) E 0 := ⟨rfl,le_rfl⟩
  have ht : Eval (Code.snd : Code (InPair I) _) (E,A,B) (A,B) 0 := ⟨rfl,le_rfl⟩
  exact (hh.pair (ht.seq hr)).weak (by omega)

theorem quotient_eval (h : Ready k w) (E A B : Sq I K) :
    ∃ P : Sq I K, (let r := Spectrum.split E B P
      Eval (quotient k) (E,A,B) (r.1,A*r.2.2) (18*w+6)) ∧ B*E*P*(B*E) = B*E := by
  obtain ⟨P,hp,he⟩ := split_eval h E B
  let r := Spectrum.split E B P
  have hi : Eval (.pair .fst (.seq .snd .snd) : Code (InPair I) (Two I)) (E,A,B) (E,B) 0 :=
    ⟨rfl,le_rfl⟩
  let W := Both (InPair I) (Outcome I)
  have h₁ : Eval (.seq .snd .fst : Code W (Block I)) ((E,A,B),r) r.1 0 := ⟨rfl,le_rfl⟩
  have h₂ : Eval (.seq .fst (.seq .snd .fst) : Code W (Block I)) ((E,A,B),r) A 0 :=
    ⟨rfl,le_rfl⟩
  have h₃ : Eval (.seq .snd (.seq .snd .snd) : Code W (Block I)) ((E,A,B),r) r.2.2 0 :=
    ⟨rfl,le_rfl⟩
  exact ⟨P,((hi.seq hp).keep (h₁.pair (h₂.call h₃ (h.times K _ _)))).weak (by omega),he⟩

theorem probe_eval (h : Ready k w) (E A : Sq I K) :
    ∃ P : Sq I K, (let r := Spectrum.split E A P
      Eval (probe k) (E,A) (r.1,r.2.1) (17*w+6)) ∧ A*E*P*(A*E) = A*E := by
  obtain ⟨P,hp,he⟩ := split_eval h E A
  let r := Spectrum.split E A P
  have h₁ : Eval (.pair .fst (.seq .snd .fst) : Code (Outcome I) (Both (Block I) Flag)) r
      (r.1,r.2.1) 0 := ⟨rfl,le_rfl⟩
  exact ⟨P,hp.seq h₁,he⟩

theorem sim_probe (s : Spectrum I K L) (h : Ready k w) :
    Sim s (18*w+6) (.isZero .arg : Code Scalar Flag) (probe k) := by
  intro E A u hv ha
  obtain ⟨P,⟨he,hw⟩,hp⟩ := probe_eval h E A
  have hh := Spectrum.split_spec (u := u) hv ha hp
  dsimp only
  erw [he]
  refine ⟨hh.1,fun i hi => ?_⟩
  obtain ⟨hl,hb,_⟩ := hh.2 i hi
  exact ⟨hl,hb,hw.trans (show 17*w+6 ≤ (18*w+6)*1 by omega)⟩

theorem sim_quotient (s : Spectrum I K L) (h : Ready k w) :
    Sim s (18*w+6) (.op .div .fst .snd : Code (Both Scalar Scalar) Scalar) (quotient k) := by
  rintro E ⟨A,B⟩ u hv ha
  obtain ⟨P,⟨he,hw⟩,hp⟩ := quotient_eval h E A B
  have hh := Spectrum.split_spec (u := fun i => (u i).2) hv (fun i hi => (ha i hi).2) hp
  dsimp only
  erw [he]
  refine ⟨hh.1,fun i hi => ?_⟩
  obtain ⟨hl,hb,hb'⟩ := hh.2 i hi
  have hh' : s.See i A (u i).1 := (ha i hl).1
  refine ⟨hl,?_,hw.trans (show 18*w+6 ≤ (18*w+6)*2 by omega)⟩
  change s.See i (Matrix.of A * (Spectrum.split E B P).2.2) (Arith.eval .div (u i).1 (u i).2)
  have ee : Arith.eval .div (u i).1 (u i).2 = (u i).1 * (u i).2⁻¹ := by
    by_cases hz : (u i).2 = 0 <;> simp [Arith.eval,hz,div_eq_mul_inv]
  rw [ee]
  exact hh'.mul hb'



theorem correct (s : Spectrum I K L) (h : Ready k w) : Correct s (18*w+6) k.mkKit := by
  refine ⟨by omega,?_,?_,sim_probe s h⟩
  · intro b E
    have hz := h.numeral_eval (A := Block I) E b
    refine ⟨fun i => ?_,hz.2.trans (by omega)⟩
    change s.See i (exec (numeral I b : Code (Block I) _) E).val _
    erw [hz.1]
    cases b
    · exact s.see_zero i
    · exact s.see_one i
  · intro o
    cases o with
    | div => exact sim_quotient s h
    | add =>
      rintro E ⟨A,B⟩ u hv hx
      have hr := plain_eval (h.plus_eval A B) E
      dsimp only [mkKit,bin]
      erw [hr.1]
      refine ⟨hv,fun i hi => ?_⟩
      have ha : s.See i A (u i).1 := (hx i hi).1
      have hb : s.See i B (u i).2 := (hx i hi).2
      exact ⟨hi,ha.add hb,hr.2.trans (show w ≤ (18*w+6)*1 by omega)⟩
    | sub =>
      rintro E ⟨A,B⟩ u hv hx
      have hr := plain_eval (h.minus_eval A B) E
      dsimp only [mkKit,bin]
      erw [hr.1]
      refine ⟨hv,fun i hi => ?_⟩
      have ha : s.See i A (u i).1 := (hx i hi).1
      have hb : s.See i B (u i).2 := (hx i hi).2
      exact ⟨hi,ha.sub hb,hr.2.trans (show w ≤ (18*w+6)*1 by omega)⟩
    | mul =>
      rintro E ⟨A,B⟩ u hv hx
      have hr := plain_eval (h.times K A B) E
      dsimp only [mkKit,bin]
      erw [hr.1]
      refine ⟨hv,fun i hi => ?_⟩
      have ha : s.See i A (u i).1 := (hx i hi).1
      have hb : s.See i B (u i).2 := (hx i hi).2
      exact ⟨hi,ha.mul hb,hr.2.trans (show w ≤ (18*w+6)*1 by omega)⟩

end Kernels
end Rank2.Extension
