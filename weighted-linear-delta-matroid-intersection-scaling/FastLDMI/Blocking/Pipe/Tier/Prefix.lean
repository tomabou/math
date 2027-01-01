import FastLDMI.Blocking.Pipe.Tier.ClipTime

/-! Every regular support selects one representative in each occupied level and all lower levels. This uses alternation only after the chain links have been installed. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w q C G p r : ℕ}
  {s : Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J L P : Finset (Fin N)}

namespace Tips

theorem copies (s : Slots (Axes T I)) (B : Matrix (Axes T I) (Axes T I) K) :
    s.track.Copies (s.expose B) := by
  intro x y h v
  have e : s.hub x = s.hub y := h
  have w (x : Axes T I) : s.awake (Track.hub (T:=T) x) := trivial
  rw [Slots.expose,if_pos (w x),Slots.expose,if_pos (w y)]
  simp only [Track.hub,Slots.address,e]

theorem proper (a : Alt (rearrange s B)) (k : Reg (rearrange s B) (axes S D)) :
    s.track.Prefix D := by
  constructor
  · intro x m y n g h
    have e : Track.hub (T:=T) x = Track.hub y := Polar.no_repeat k
      (FastLDMI.mem_first.mpr m) (FastLDMI.mem_first.mpr n) (fun i _ => by
        rw [a.skew,a.skew i (Track.hub y)]
        exact congrArg Neg.neg (Track.equal_rows (copies s B) g h _))
    exact Sum.inl.inj (Sum.inr.inj e)
  intro x m t
  obtain ⟨v,h,e,_⟩ := k.edge_minor a (FastLDMI.mem_first.mpr m)
  obtain ⟨y,rfl,w⟩ := Track.edge_only t e
  exact ⟨y,mem_second.mp (mem_erase.mp h).2,w⟩

abbrev Heavy (s : Slots (Axes T I)) (H : Finset (Axes T I)) (x : Axes T I) :=
  s.hub x ∈ H ∧ 3 ≤ s.height x

theorem level (a : Compressed.Shape s H) (x : Axes T I) :
    s.track.level x = s.height x - 1 := by simp [Slots.track,a.full]

theorem predecessor (a : Compressed.Shape s H) (h : Heavy s H x) :
    ∃ y, s.track.follows x y := by
  obtain ⟨y,_,e,p⟩ := a.valid.packed x (by rw [a.full];simp) (s.height x - 1) (by have := h.2;omega)
  refine ⟨y,e.symm,?_⟩
  rw [level a,level a,p]
  have := h.2
  omega

end Tips

end
end FastLDMI.Blocking.Tree.Tier
