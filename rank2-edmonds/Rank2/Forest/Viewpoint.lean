import Rank2.Forest.Votes
import Rank2.Forest.With

/-! A temporary register file may guide a labelled search without
being passed to subsequent searches. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run Internal

variable {I : Type*} {J K : Type} [Field K] [DecidableEq K] {A B : Wire} {V : I → Wire}
    {m p w h u t : ℕ} {Y : Memory m p} {C : Mid m K}
    {R : EntryTable m p K} {v z : Probe p K} {s : Sight A Y}
    {x : A K} {y : B K} {g : Gauge K} {f : Flow A V} {q : Code B A}
    {P : ∀ i, V i K → Prop} {Q : J → Prop} {k : ∀ i, Select (Both A (V i)) J}

def Flow.survey (f : Flow A V) (k : ∀ i, Select (Both A (V i)) J) : Select A J :=
  f.retain.bind fun i => (k i).bind fun j => .send j .fst

theorem Arrives.survey (hf : Arrives g f x P w h)
    (hk : ∀ i a, P i a → Selects g (k i) (x,a) Q u t) :
    Selects g (f.survey k) x Q (w+u) (max h t) := by
  refine Arrives.bind hf.retain ?_
  rintro i ⟨x',a⟩ ⟨hx,ha⟩
  change x' = x at hx
  subst x'
  refine (Arrives.bind (v := 0) (b := 0) (hk i a ha) ?_).weaken le_rfl (by omega)
  rintro j _ ⟨hj,rfl⟩
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨hj,rfl⟩

def Sight.pull (s : Sight A Y) (q : Code B A) : Sight B Y :=
  ⟨s.advice,.seq q s.rows,fun i => .seq q (s.q i)⟩

theorem Sight.Ready.pull (hs : s.Ready g x C R v z w h)
    (hq : Meets (q.run (height g) y) x 0 0) :
    (s.pull q).Ready g y C R v z w h :=
  ⟨hs.prepared,hs.taught,⟨(Code.seq_meets hq hs.table.run).weaken le_rfl (by omega),
    hs.table.low⟩,fun i => (Gives.seq hq (hs.base i)).weaken (by omega) (by omega),
    hs.lower,hs.small⟩

end Rank2.Forest
