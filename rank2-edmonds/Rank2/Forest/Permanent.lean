import Rank2.Forest.Screen

/-!
# Permanent obstructions

A failed internal test at a collapsed input column can always be recorded
using one actual column, unless a simpler two-column minor suffices. None
of the resulting records depends on the choice of the common probe v.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K J : Type} [Field K] {D B A : Support m}
    {T : Tree B} {C : Mid m K} {b : Right m K}
    {R : Matrix (Line m) J K}

inductive Permanent (B : Support m) (C : Mid m K) (R : Matrix (Line m) J K) : Prop where
  | two : RankTwo B (actual R) → Permanent B C R
  | self {i : Fin m} : B i = true → Witness C (actual R) i i → Permanent B C R
  | probe (W : Support m) (U : Tree W) (c : J) : Inside W B → Live W (actual R c) →
      U.Oriented C (actual R c) →
      ¬Local (U.predicted C (actual R c)) C (actual R c) W → Permanent B C R

theorem Permanent.mono (h : Permanent B C R) (hi : Inside B A) : Permanent A C R := by
  cases h with
  | two hr =>
    obtain ⟨c,d,p,q,hp,hq,he⟩ := hr
    exact .two ⟨c,d,p,q,hi _ hp,hi _ hq,he⟩
  | self hm he => exact .self (hi _ hm) he
  | probe W U c hw hl hu he =>
    exact .probe W U c (fun i e => hi i (hw i e)) hl hu he

theorem Permanent.obstruct (h : Permanent B C R) : Obstruction D B T C b R := by
  cases h with
  | two hr => exact .two hr
  | self hm he => exact .self hm he
  | probe W U c hw hl hu he => exact .retained W U c hw hl hu he

theorem oriented_rescale {b' : Right m K} {x : K} (ho : T.Oriented C b) (hx : x ≠ 0)
    (he : ∀ i, B i = true → col b' i = x • col b i) : T.Oriented C b' := by
  intro i hi hn
  have hp := T.stays i hi
  have hh := ho i hi hn
  unfold orient at *
  simp only [he i hi,he _ hp,Matrix.mul_smul,smul_wedge,wedge_smul]
  exact ⟨mul_ne_zero hx (mul_ne_zero hx hh.1),mul_ne_zero hx (mul_ne_zero hx hh.2)⟩

theorem recover_probe {b' : Right m K} {x : K} (ho : T.Oriented C b) (hl : Live B b)
    (hx : x ≠ 0) (he : ∀ i, B i = true → col b' i = x • col b i)
    (h : Local (T.predicted C b') C b' B) : Local (T.predicted C b) C b B := by
  have hb : Local (T.predicted C b') C b B := by
    refine local_rescale h (fun _ e => e) (x := 1) (y := x⁻¹) (by simp) ?_
    intro i hi
    rw [he i hi,inv_smul_smul₀ hx]
  have hl' : Live B b' := fun i hi => by rw [he i hi]; exact smul_ne_zero hx (hl i hi)
  have hm := T.active (oriented_rescale ho hx he) hl'
  have ht : Tests B (T.predicted C b') C b (fun _ : Unit => b) := ⟨hl,hb,fun _ => hb⟩
  exact (ho.linked _).local_main (fun _ e => e) ht.extend (fun i hi => (hm i hi).1)

variable [Fintype J] {v : Matrix J Unit K}

theorem actual_nonzero (hl : Live B (R*v)) (T : Tree B) :
    ∃ c, R (T.inputPos (R*v)) c ≠ 0 := by
  have hp : (R*v) (T.inputPos (R*v)) () ≠ 0 := pivot_ne (hl _ T.mem)
  by_contra! h
  apply hp
  simp [Matrix.mul_apply,h]

theorem permanent_screen (T : Tree B) (hl : Live B (R*v))
    (h : ¬ Screen B C (R*v) R) : Permanent B C R := by
  by_cases hr : RankTwo B (actual R)
  · exact .two hr
  have hon := (line_iff (q := T.inputPos (R*v)) (v := v) T.mem
    (pivot_ne (hl _ T.mem))).mpr hr
  have hd : ¬ ∀ i, B i = true → orient C (R*v) i i = 0 := fun e => h ⟨hon,e⟩
  push Not at hd
  obtain ⟨i,hi,he⟩ := hd
  exact .self hi (orient_witness he)

theorem permanent_internal (hl : Live B (R*v)) (ho : T.Oriented C (R*v))
    (h : ¬Local (T.predicted C (R*v)) C (R*v) B) : Permanent B C R := by
  by_cases hr : RankTwo B (actual R)
  · exact .two hr
  obtain ⟨c,hc⟩ := actual_nonzero hl T
  obtain ⟨x,hx⟩ := (line_iff (q := T.inputPos (R*v)) (v := v) T.mem
    (pivot_ne (hl _ T.mem))).mpr hr c
  have hn : x ≠ 0 := by
    intro he
    have hr' := hx T.root T.mem
    rw [he,zero_smul] at hr'
    exact hc (congrArg (fun z : Vec K => z (pivotIndex (R*v) T.root) ()) hr')
  refine .probe B T c (fun _ e => e) ?_ (oriented_rescale ho hn hx)
    (fun he => h (recover_probe ho hl hn hx he))
  intro i hi
  rw [hx i hi]
  exact smul_ne_zero hn (hl i hi)

theorem permanent_failed (hl : Live B (R*v)) (ho : T.Oriented C (R*v))
    (c : J) (h : ¬Local (T.predicted C (R*v)) C (actual R c) B) :
    Permanent B C R := by
  by_cases hr : RankTwo B (actual R)
  · exact .two hr
  obtain ⟨x,hx⟩ := (line_iff (q := T.inputPos (R*v)) (v := v) T.mem
    (pivot_ne (hl _ T.mem))).mpr hr c
  exact permanent_internal hl ho (fun he => h
    (local_rescale he (fun _ e => e) (x := 1) (y := x) (by simp) hx))

theorem classify (hl : Live B (R*v)) (ho : T.Oriented C (R*v))
    (h : Obstruction D B T C (R*v) R) :
    Permanent B C R ∨ ∃ i j, B i = true ∧ D j = true ∧ B j = false ∧
      Exterior C (actual R) i j ∧ (orient C (R*v) i j = 0 ∨ orient C (R*v) j i = 0) := by
  cases h with
  | two hr => exact Or.inl (.two hr)
  | self hm he => exact Or.inl (.self hm he)
  | probe c he => exact Or.inl (permanent_failed hl ho c he)
  | retained W U c hw hl hu he => exact Or.inl (.probe W U c hw hl hu he)
  | external hm hd hn hex hz => exact Or.inr ⟨_,_,hm,hd,hn,hex,hz⟩

end Rank2.Forest
