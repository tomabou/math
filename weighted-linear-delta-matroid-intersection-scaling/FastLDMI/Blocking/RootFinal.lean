import FastLDMI.Blocking.Readout

/-! Solve and decode the compiled root instance. -/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


open MM Emit

variable {w : ℕ} {axis : Axis (V T I R)} {L : List (Marked (V T I R))}
    {z : Stamp (V T I R)}

variable {B : Stock T I R K} {u : Family T I R K} {rr : Axis R} {j₀ : R}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}

variable [DecidableEq K] {e : V T I R ≃ Fin w}
    {state : Roster T I R K} {Z : List (Stamp (V T I R))}
variable {tt : Axis T} {m : ℕ} {s₀ : LocalTable T I R K m}
variable {ii : Axis I} {q' : Layout T I R K (Deck.Addr m)}
    {gain goal : ℕ} {ε C₀ : ℝ} {g : Seed}

def LocalTable.data (s : LocalTable T I R K m) : Root.Data K (m+m+1) :=
  ⟨s.matrix,s.info.source,s.info.member,s.info.price,s.info.mate⟩

def resolve (tt : Axis T) (ii : Axis I) (g : Seed) (goal d : ℕ)
    (s : LocalTable T I R K m) :=
  let v := Root.issue g goal d s.data
  let y := readout tt ii s.info v.value
  (⟨y.value,1+5+5+4+v.cost+1+4+y.cost⟩ : Result (Solution T I))

def outputCost (m tt ii : ℕ) :=
  20+10*(1+(m+m+1)+tt+ii)*Sparse.Step.fee (m+m+1)

private theorem charge {i j b : ℕ} {u : ℝ} (h : (i:ℝ) ≤ u) (q : j ≤ b) :
    ((1+5+5+4+i+1+4+j:ℕ):ℝ) ≤ ((20+b:ℕ):ℝ)+u := by
  have : (j:ℝ) ≤ b := Nat.cast_le.mpr q
  push_cast; linarith

set_option maxRecDepth 5000 in
theorem resolve_spec (tt : Axis T) (ii : Axis I) (h : Root.Rate g ε C₀)
    (he : 0 < ε) (goal : ℕ) (x : Top M F d j₀ s₀) :
    let y := resolve tt ii g goal d s₀
    Win M d goal y.value.2.2 y.value.1 y.value.2.1 ∧
    (y.cost:ℝ) ≤ (outputCost m tt.len ii.len : ℝ)+
      (Root.overhead C₀ ε+420)*Root.scale (m+m+1+(d+1)) y.value.2.2 ε := by
  obtain ⟨P,u,B,q,f,t,z,w⟩ := x
  have p : Bottom F d univ 0 := .inl ⟨rfl,rfl⟩
  let b := w.indexed.blueprint f t z p (tip j₀)
  let G := b.recordsOf
  let l := rungs F d P univ B q
  have exactData : Root.Exact G l.sources s₀.data := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i; dsimp only [LocalTable.data]; rw [w.contents]; exact Layout.terminal_iff
    · intro i; dsimp only [LocalTable.data]; rw [w.contents]; exact w.indexed.member
    · exact w.entries.trans (w.indexed.expression f t z p (tip j₀)).symm
    · dsimp only [LocalTable.data]; rw [w.contents]; rfl
    dsimp only [LocalTable.data]; rw [w.contents]; rfl
  let v := Root.issue g goal d s₀.data
  obtain ⟨k,c⟩ := Root.issue_spec exactData b.frame h he goal
  obtain ⟨r,mw⟩ := b.station.win ⟨b.origin⟩ k.grant
  have a : (Blocking.Replay.recover s₀.info.exit s₀.info.out s₀.info.items v.value.1.2).Nodup := by
    rw [w.contents]
    exact w.indexed.recovered t z k.same r
  obtain ⟨v₀,y⟩ := readout_spec tt ii s₀.info v.value k.unique k.same a
  let H := harvest l (Layout.claim q) v.value.1.2.toFinset
  let L := terminals (Layout.key q (tip j₀)) v.value.1.1.toFinset
  have e : (readout tt ii s₀.info v.value).value = (L,H,v.value.2) := by
    rw [v₀,w.contents]
    exact congrArg (fun s => (L,s,v.value.2)) (w.indexed.agreement r.toClosed)
  dsimp only [resolve]
  change Win _ _ _ (readout tt ii s₀.info v.value).value.2.2
    (readout tt ii s₀.info v.value).value.1 (readout tt ii s₀.info v.value).value.2.1 ∧
    ((1+5+5+4+v.cost+1+4+(readout tt ii s₀.info v.value).cost:ℕ):ℝ) ≤
      (outputCost m tt.len ii.len : ℝ)+(Root.overhead C₀ ε+420)*Root.scale
        (m+m+1+(d+1)) (readout tt ii s₀.info v.value).value.2.2 ε
  rw [e]
  exact ⟨mw,charge c y⟩

end
end FastLDMI.Blocking.Regions
