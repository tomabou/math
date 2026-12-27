import WLMI.ThreadBits.SurveySound
import WLMI.ThreadBits.Equipment

/-! # All tapes and the actual value returned through a link of two jets -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


open LV
open Twin (draw Joint)

theorem good_tape {s : Source X} {s' : Source X'} (h : Twin.Tapes I s s') (w : K) (u : X) :
    Good C w k (I.repr u) ∧ (convert C I).repr (K:=ℚ) u = I.repr u := by
  induction h with
  | empty => exact ⟨(by rintro _ h; cases h),rfl⟩
  | fair => exact ⟨good_bit,rfl⟩
  | pair _ _ ih jh =>
    exact ⟨(ih u.1).1.pair (jh u.2).1,congrArg₂ Value.prod (ih u.1).2 (jh u.2).2⟩
  | array _ _ ih =>
    exact ⟨good_array.mpr (fun i => (ih (u i)).1),
      congrArg Value.array (funext (fun i => (ih (u i)).2))⟩

variable {A : Link X X} {B : Link Y Y} {H : Link Z Z} {P : Jet K X Y} {Q : Jet K Y Z}

theorem convert_joint (h : Joint (shadow C) A B P P) :
    Joint C.link (convert C A) (convert C B) P P := by
  obtain ⟨U,hU,hp⟩ := h
  have ht : ∀ {X X' : Type} {I : Link X X'} {s : Source X} {s' : Source X'},
      Twin.Tapes I s s' → Twin.Tapes (convert C I) s s' := by
    intro _ _ _ _ _ h
    induction h with
    | empty => exact .empty
    | fair => exact .fair
    | pair _ _ ih jh => exact .pair ih jh
    | array _ _ ih => rw [convert_vec]; exact .array _ ih
  exact ⟨_,ht hU,convert_program hp⟩

theorem Easy.jet (L : Laws C) (R : RunsPair C) (h : Easy (tree P.body) t)
    (hp : Joint (shadow C) A B P P) {w : K} (hw : w ≠ 0) (hv : C.g.short b w)
    {x : X} (hx : Good C w b (A.repr x)) :
    JTrace C (b+t) P ((convert C A).repr x) := by
  intro ξ
  obtain ⟨u,hu⟩ := Setup.loaded hp.tape ξ
  obtain ⟨g,v⟩ := good_tape (C:=C) (k:=b) hp.tape w u
  rw [hu,← v]
  exact Easy.safe L R h hp.body hw hv (x:=(x,u)) (hx.pair g)

theorem Easy.result (L : Laws C) (R : RunsPair C) (h : Easy (tree P.body) t)
    (hp : Joint (shadow C) A B P P) {w : K} (hw : w ≠ 0) (hv : C.g.short b w)
    {x : X} (hx : Good C w b (A.repr x)) (u : P.Space) :
    Good C w (b+t) (B.repr (Height.Flow.out P x u)) :=
  (h.sound L R hp.body rfl hw hv le_rfl (x,u)
    (hx.pair (good_tape hp.tape _ u).1)).2

end WLMI.ThreadBits.Scanning
