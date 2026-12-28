import GMP.Panels.TipGuard

/-!
# No dummy tip occupies a scanned unit slot

A pivot introduces a labeled tip without adding it to a bucket.
Installations append only fresh labels.
-/

namespace GMP.Panels

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {c : Config V} {s t : State V Bit} {k : ℕ} {x y z : V} {d : Step2 V}

def Unlisted (s : State V Bit) :=
  ∀ e ∈ s.dummy, s.labeled e.1 = true ∧ ¬s.Listed e.1

namespace Unlisted

variable (h : Unlisted s)

omit [Fintype V] [DecidableEq V] in
theorem append {l : List V} {lev : V → ℕ} (empty : ¬s.Listed x)
    (more : t.vl = s.vl.push l lev) (off : x ∉ l) : ¬t.Listed x := by
  rintro ⟨p,m⟩
  rw [more,VL.push] at m
  exact empty ⟨p,(List.mem_append.mp m).resolve_right (fun hit => off (List.mem_filter.mp hit).1)⟩

omit [Fintype V] in
theorem prepare (h : Unlisted s) (c : Config V) (x y : V) :
    Unlisted (c.prepare s x y) := h

omit [Fintype V] in
theorem lower (h : Unlisted s) (c : Config V) (p : List V) (y : V) (fresh : Option V)
    (off : s.labeled (c.mate y) = false) : Unlisted (c.lower s p y fresh) := by
  intro e m
  obtain ⟨lab,no⟩ := h e m
  refine ⟨?_,append no (l := [c.mate y]) (lev := fun z =>
    Path.level c.real ((c.lower s p y fresh).path z)) rfl ?_⟩
  · simp [Config.lower,lab]
  intro hit
  rw [List.mem_singleton.mp hit,off] at lab
  contradiction

omit [Fintype V] in
theorem pivot (h : Unlisted s) (free : ¬s.Listed d.tip) : Unlisted (s.pivot d) := by
  intro e m
  rcases mem_insert.mp (show e ∈ insert (d.tip,d.bud) s.dummy from m) with rfl|m
  · exact ⟨by simp [State.pivot],free⟩
  exact ⟨by simp [State.pivot,(h e m).1],(h e m).2⟩

omit [Fintype V] in
theorem install (h : Unlisted s) (c : Config V) (f : Fork V)
    (paths : V → List V) (r : Option (V × V)) :
    Unlisted (s.install c (s.batch c f) paths r) := by
  intro e m
  obtain ⟨lab,no⟩ := h e m
  refine ⟨?_,append no (l := s.live (s.batch c f))
    (lev := fun z => Path.level c.real (paths z)) rfl ?_⟩
  · simp [State.install,lab]
  intro hit
  have z : e.1 ∈ s.batch c f := (List.mem_filter.mp hit).1
  simp [State.batch,lab] at z

theorem join (h : Unlisted s) (k : ℕ) (mask : V → Bool) (x y : V) :
    Unlisted (s.join k mask x y) := h

end Unlisted

end GMP.Panels

