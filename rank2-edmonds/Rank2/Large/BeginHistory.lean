import Rank2.Large.Order
import Rank2.Large.RefreshHistory

/-! One empty right bank and q empty equation banks. All are
advanced to the first request before the first search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}

namespace Program
variable (P)
def blankCost := 26*(P.kernels.N*P.kernels.N) + Fintype.card B*2 +
    Layers.startCost q P.kernels.N (Fintype.card B)

def blankPeak (b : ℕ) :=
  max (Residual.peak P.kernels.N P.kernels.c b)
    (Residual.peak P.kernels.N P.kernels.c (P.level b)+2)

end Program

namespace History

abbrev Source (m : ℕ) (I J : Type) :=
  Both (Mat J (Line m)) (Mat (Line m) (AddrSet (Line m) I))

def blank (m s q : ℕ) (I J B : Type) [Fintype J] [Fintype I] [Fintype B] :
    Code (Source m I J) (Tape m s q I J B) :=
  .pair (.seq .fst (Bank.start B s)) (.seq .snd (Layers.prepare B m s q))

def names (m q : ℕ) (J B : Type) : Slots m q J B :=
  ⟨fun _ => ∅,Series.replicate (Layers.emptyLabels B m) q⟩

def beginAt (P : Program d m s q c I J C U B) (v : View m I J C U) :
    Flow (Source m I J) (Tape m s q I J B) (Slots m q J B) :=
  ((Request.readAll P v).bind fun a =>
    roll P (Request.blank m I B) a (names m q J B)).pre (blank m s q I J B)

omit [DecidableEq I] [DecidableEq B] [Online.Address I] [Online.Address J] [Online.Address C] [Online.Address U] [Online.Address B] in
theorem blank_ok (he : Ready P M g b z D) (t : Control m s I J C U K) :
    ∃ y : History m s q I J B K, y.SoundAt P g b D t (Request.blank m I B) ∧
      y.slots = names m q J B ∧
      Meets ((blank m s q I J B).run (height g) (D.Rᵀ,raw D.C D.L))
        y.tape P.blankCost (P.blankPeak b) := by
  obtain ⟨T,hT,h₁⟩ := Bank.start_ok he.right B
  obtain ⟨x,hx,hj,h₂⟩ := Layers.prepare_ok he.kernel.limits B t.p
    (D.epoch t.site t.p t.back) q
  let y : History m s q I J B K := ⟨fun _ => ∅,T,x⟩
  have hf : Meets ((Code.fst : Code (Source m I J) _).run (height g) (D.Rᵀ,raw D.C D.L))
      D.Rᵀ 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs : Meets ((Code.snd : Code (Source m I J) _).run (height g) (D.Rᵀ,raw D.C D.L))
      (raw D.C D.L) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨y,⟨hT,hx⟩,?_,?_⟩
  · exact congrArg (Slots.mk (fun _ => ∅)) hj
  · have h := pair_meets (seq_meets hf h₁) (seq_meets hs h₂)
    simp only [zero_add,zero_max] at h
    exact h

omit [Online.Address C] [Online.Address U] in
theorem begin_ok (he : Ready P M g b z D) (t : Control m s I J C U K)
    (hp : t.p.Valid (Fintype.card C)) :
    ∃ y : History m s q I J B K, y.Sound P g b D t ∧
      Flow.Holds (beginAt P t.toView) (height g) (D.Rᵀ,raw D.C D.L)
        y.tape y.slots (P.blankCost + (P.rollCost + P.historyCap))
        (max (P.blankPeak b) (P.rollPeak b)) := by
  obtain ⟨y,hy,hj,h₁⟩ := blank_ok he t
  have ha : (Request.blank m I B).Larger (request P t.toView) :=
    ⟨fun _ => empty_subset _,fun _ => empty_subset _⟩
  obtain ⟨y',_,hy',h₂⟩ := roll_ok he hy ha
  rw [hj] at h₂
  have h₃ := Request.readAll_ok he.fits (v := t.toView) hp (height g) y.tape
  have h₄ := h₃.bind (f := fun a => roll P (Request.blank m I B) a (names m q J B)) h₂
  exact ⟨y',hy',(h₄.pre h₁).weaken
    (by unfold Program.rollCost; have := P.history_fit he.fits (a := Request.blank m I B)
          (a' := request P t.toView) (y := y) (y' := y'); omega) le_rfl⟩

end History
end Rank2.Large.Trial
