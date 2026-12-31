import Rank2.Forest.NumericalSize

/-! Read the requested gap directly from the finished pass. Quiet
motions keep a valid pivot without having to recompute it. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Numerical
open Internal Space Meso Meso.Delay Code Run Circuit Loop Pencil Transfer
open scoped Classical

variable {m n p c u h d w b i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {g : Gauge K} {z : Fin d → K} {x y : Fin m → K}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}
    {a : Data n p m K} {s : Support m} {Y : Memory m p}


theorem height_pos (j : Design m n p) : 0 < j.limit := Nat.succ_pos _

theorem wide (j : Design m n p) : 8*m ≤ j.limit*j.gap := by
  have hi := Nat.mod_lt (8*m) j.terms.pos
  have ht := Nat.mod_add_div (8*m) j.gap
  rw [Design.limit,Tariffs.cap,Nat.succ_mul (8*m/j.gap) j.gap,Nat.mul_comm (8*m/j.gap) j.gap]
  omega

omit [DecidableEq K] in
theorem improved (hs : State a s x i L C R) (hy : Badge.Increased C L R x y) :
    i < numeric a s y := by
  obtain ⟨S,hS,he⟩ := hy
  have ht := hs.increase hS he
  rw [show x+(y-x) = y by abel] at ht
  exact ht

omit [DecidableEq K] in
theorem moved {L' : Matrix (Fin n) (Line m) K} {C' : Mid m K} {R' : EntryTable m p K}
    (hs : State a s x i L C R) (hy : Quiet x L C R y L' C' R') :
    State a s y i L' C' R' := by
  obtain ⟨S,hS,he,rfl,rfl,rfl⟩ := hy
  have ht := hs.advance hS he
  rw [show x+(y-x) = y by abel] at ht
  exact ht

omit [DecidableEq K] in
theorem stopped {Z : Memory m p} {y : Closing m n p K}
    (hs : State a s x i L C R) (hy : Halt j g c u Y Z x L C R y) :
    Stage.Close a s y.2.1 (j.gap-1) := by
  have hz := moved hs hy.quiet
  obtain ⟨o,v,ho,hb⟩ := hy.report
  have hd := hz.finished hy.prepared ho hy.first hb j.terms.pos (height_pos j) (wide j)
  rw [Stage.Close,hz.numeric]
  have := j.terms.pos
  omega

abbrev InputW (d m n p : ℕ) :=
  Both (Point d) (Both (Point m) (Tables n p m))

def recover (d m n p : ℕ) :
    ∀ r : Option (Memory m p), Code (Both (InputW d m n p) (End n r)) (Point m)
  | none => .snd
  | some _ => .seq .snd (.seq .snd .fst)

def Result (i k : ℕ) (g : Gauge K) (u : ℕ) (a : Data n p m K)
    (s : Support m) (y : Point m K) :=
  Stage.Bounded g u y ∧ (i < numeric a s y ∨ Stage.Close a s y k)

theorem recovered {r : Option (Memory m p)} {W : End n r K} {ξ : InputW d m n p K}
    (hs : State a s x i L C R) (hy : Final j g c u Y x L C R r W) :
    Runs g (recover d m n p r) (ξ,W) (Result i (j.gap-1) g (u+c+3) a s) 0 0 := by
  cases r with
  | none =>
    exact ⟨W,⟨rfl,le_rfl,le_rfl⟩,hy.2,.inl (improved hs hy.1)⟩
  | some Z =>
    change Halt j g c u Y Z x L C R W at hy
    exact ⟨W.2.1,⟨rfl,le_rfl,le_rfl⟩,hy.bounded.mono (by omega),.inr (stopped hs hy)⟩

end Rank2.Forest.Epoch.Numerical

