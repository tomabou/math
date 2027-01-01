import WLMI.SetupHeight.Wrappers

/-!
# Candidate and verifier at the exact alarm boundary

If a candidate is interrupted the verdict routine is skipped. On a
completed candidate the verdict receives the original input and the
representation of a typed answer, even on a failing tape.
-/
noncomputable section
namespace WLMI.Setup
open Twin History WeightBits BodyHeight LV PivotBits.TraceCheck
variable {k t : ℕ} {X Y Z : Type} {I : Link X X} {J : Link Y Y}
  {p : Jet ℚ X Y} {x : V}

def Limited (k t : ℕ) (p : Jet ℚ X Y) (x : V) :=
  SafeShape k (draw p.tape, .alarm t (tree p.body)) x

theorem Limited.of_full (h : SafeShape k (draw p.tape,tree p.body) x) :
    Limited k t p x := fun ξ => safe_alarm (h ξ) _

theorem loaded {s : Source X} (hs : Tapes I s s) (ξ : (draw s).Space) :
    ∃ z, (draw s).load (K:=ℚ) ξ = I.repr z := by
  obtain ⟨e,he⟩ := hs.loader ℚ
  exact ⟨e.symm ξ,by simpa only [Equiv.apply_symm_apply] using he (e.symm ξ)⟩

theorem jet_result (h : Joint (base (@Eq ℚ)) I J p p) (u : X)
    (ξ : (draw p.tape).Space) :
    ∃ y : Y, out (tree p.body) (.prod (I.repr u) ((draw p.tape).load ξ)) = J.repr y := by
  obtain ⟨w,hw⟩ := loaded h.tape ξ
  refine ⟨(p.body.run (u,w)).1,?_⟩
  rw [hw]
  change out (tree p.body) ((Twin.pair I h.rel).repr (u,w)) = _
  unfold out
  rw [erase_observe,h.body.erased]
  rfl

theorem safe_guarded (h : Joint (base (@Eq ℚ)) I J p p) (u : X)
    (q : Model.Cmd ℚ (X × Y) (Option Z))
    (hc : Limited k t p (I.repr u))
    (hq : ∀ y : Y, OK k (tree q) (.prod (I.repr u) (J.repr y))) :
    SafeShape k (code (p.guarded t q)) (I.repr u) := by
  intro ξ
  apply PivotBits.TraceCheck.opt
  · exact hc ξ
  · exact free rfl
  · intro v hv
    apply PivotBits.TraceCheck.seq
    · exact free rfl
    obtain ⟨y,hy⟩ := jet_result h u ξ
    have he : v = J.repr (K:=ℚ) y := (alarm_result (t:=t) (c:=tree p.body)
      (x:=.prod (I.repr u) ((draw p.tape).load ξ)) hv).trans hy
    subst v
    exact hq y

end WLMI.Setup
