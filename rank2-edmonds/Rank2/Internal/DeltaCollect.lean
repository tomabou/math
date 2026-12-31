import Rank2.Internal.DeltaTests

/-! Explicitly enumerate the changes to the two mutable column indices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Delta
open History Large Large.Flow Internal
variable {m k d h b w : ℕ} {W : Wire} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {x : W K} {e : Line m} {E E' : Finset (Line m)}
  {C C' : Route m} {u u' : Cover m} {l l' : Log m K}

abbrev Two (m : ℕ) := Both (Mask m) (Mask m)
abbrev Three (m : ℕ) := Both (Two m) (Mask m)

def retired (m : ℕ) : Flow (Two m) (Two m) (List (Line m)) :=
  select fun e => Frag.both (Frag.opposite (awake .snd e.1)) (awake .fst e.1)

def retiring (C C' : Route m) : Flow W W (List (Line m)) :=
  (retired m).runOn (.pair (mask C.live) (mask C'.live))

theorem retiring_ok (g : Gauge K) (x : W K) (C C' : Route m) :
    Holds (retiring C C') (height g) x x
      (picked (Lens.sites (C'.dead \ C.dead))) (58*m) 0 := by
  let v : Two m K := (bits C.live,bits C'.live)
  have h₁ : Cost g (.fst : Code (Two m) (Mask m)) v (bits C.live) 0 0 :=
    Cost.fst (B:=Mask m) (D:=Mask m) (fun _ => trivial) _
  have h₂ : Cost g (.snd : Code (Two m) (Mask m)) v (bits C'.live) 0 0 :=
    Cost.snd (A:=Mask m) (B:=Mask m) _ (fun _ => trivial)
  have hr : Holds (retired m) (height g) v v (picked (Lens.sites (C'.dead \ C.dead)))
      (17*(2*m)) 0 := by
    apply select_ok (w:=16)
    intro e
    exact ((awake_ok h₂ e.1).opposite.both (awake_ok h₁ e.1)).iff (by simp)
  exact (hr.runOn ((mask_ok g x C.live).pair (mask_ok g x C'.live)).run).weaken
    (by omega) le_rfl

def opened (u u' : Cover m) : Flow (Three m) (Three m) (List (Line m)) :=
  select fun e => Frag.both (active u' (.seq .fst .snd) e)
    (Frag.opposite (old u (.seq .fst .fst) .snd e))

def closed (u u' : Cover m) : Flow (Three m) (Three m) (List (Line m)) :=
  select fun e => Frag.both (old u (.seq .fst .fst) .snd e)
    (Frag.opposite (active u' (.seq .fst .snd) e))

def toggles (u u' : Cover m) (E : Finset (Line m)) :
    Flow W W (List (Line m) × List (Line m)) :=
  ((opened u u').bind fun v => (closed u u').map (Prod.mk v)).runOn
    (.pair (.pair (mask u.route.live) (mask u'.route.live)) (mask E))

theorem toggles_ok (g : Gauge K) (x : W K) (u u' : Cover m) (E : Finset (Line m)) :
    Holds (toggles u u' E) (height g) x x
      (picked (u'.active \ (u.active \ E)),picked ((u.active \ E) \ u'.active)) (128*m) 0 := by
  let v : Three m K := ((bits u.route.live,bits u'.route.live),bits E)
  have hp : Cost g (.fst : Code (Three m) (Two m)) v (bits u.route.live,bits u'.route.live) 0 0 :=
    Cost.fst (B:=Two m) (D:=Mask m) ⟨fun _ => trivial,fun _ => trivial⟩ _
  have h₁ : Cost g (.snd : Code (Three m) (Mask m)) v (bits E) 0 0 :=
    Cost.snd (A:=Two m) (B:=Mask m) _ (fun _ => trivial)
  have ho : Holds (opened u u') (height g) v v (picked (u'.active \ (u.active \ E)))
      (23*(2*m)) 0 := by
    apply select_ok (w:=22)
    intro e
    exact ((active_ok hp.right e).both (old_ok hp.left h₁ e).opposite).iff Finset.mem_sdiff.symm
  have hc : Holds (closed u u') (height g) v v (picked ((u.active \ E) \ u'.active))
      (23*(2*m)) 0 := by
    apply select_ok (w:=22)
    intro e
    exact ((old_ok hp.left h₁ e).both (active_ok hp.right e).opposite).iff Finset.mem_sdiff.symm
  have hr := ((mask_ok g x u.route.live).pair (mask_ok g x u'.route.live)).pair (mask_ok g x E)
  exact ((ho.bind (hc.map (Prod.mk _))).runOn hr.run).weaken (by omega) le_rfl

end Rank2.Local.Delta
