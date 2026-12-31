import Rank2.OnlineSecant.Stages

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

abbrev Answers (m : ℕ) := Fin m → Signal m

def signals (σ : I ↪ Fin m) (a : Answers m) (i : I) := a (σ i)

def dummy (i : Fin m) : Signal m := ⟨i,i,false⟩

@[macro_inline] def idleFF {q : Code A (Point m)} (e : EC q c t) (hi : IsEmpty I) :
    FF' (Secant.idle q hi) (signals σ) c (t+1) := by
  unfold Secant.idle
  rw [show (fun i => (hi.false i).elim : I → Signal m) = signals σ dummy from
    funext fun i => (hi.false i).elim]
  exact FF'.send _ e

def rules (x : Frame m) (y : J) (T : Type) (a : Answers m) :
    Run (List (Test (Key m J T))) :=
  let q := write (fun i => [Signal.rule (T:=T) y (a i)]) 524288 x.ids
  .step q.val q.work

variable [Address I] [Fintype I] {x : Frame m} {f : I → Bool}

theorem rules_ok (h : Valid x σ G) (y : J) (T : Type) (a : Answers m) :
    Post (rules x y T a) (524320*m+16) 0 (· = ruleList y (signals σ a)) := by
  unfold rules
  refine ⟨?_,?_,le_rfl⟩
  · dsimp only [Run.step]
    rw [(write_ok ..).1,h.ids,List.flatMap_map]
    rfl
  · dsimp only [Run.step]
    rw [(write_ok ..).2]
    simp only [List.length_flatMap,List.length_singleton,List.map_const',
      List.sum_replicate,smul_eq_mul,mul_one]
    have := h.labels
    omega

def rejoin (b : Support m) (l r : Answers m) : Run (Answers m) :=
  let w := fill fun i => Run.step (if b i then l i else r i) 32
  .step w.val.get w.work

omit [Address I] [Fintype I] in
theorem rejoined (b : Support m) (hb : ∀ i, b (σ i) = f i) (l r : Answers m) :
    Post (rejoin b l r) (45*m+9) 0
      (fun z => signals σ z = recombine f (signals (leftMap σ f) l) (signals (rightMap σ f) r)) := by
  let g := fun i => Run.step (if b i then l i else r i) 32
  have h := fill_ok (f:=g) (w:=32) (b:=0)
    (P:=fun i v => v = if b i then l i else r i)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  refine ⟨?_,h.work.trans (by unfold UniformDense.fillW;omega),le_rfl⟩
  funext i
  change (fill g).val.get (σ i) = _
  rw [h.val,hb,recombine]
  split <;> rfl

end Rank2.OnlineSecant

