import Rank2.Resize.Algorithm
import Rank2.OnlineExtension.Interface

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.UniformResult
open UniformMM (Config)
open Polynomial OnlineExtension
open UniformDense (pass Same Post)
open Synth (Answers)
variable {n p m b C w d : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {B : Config} {A D E s ε : ℝ} {full : Bool} {P Q : ℕ[X]} {u : Engine}
    {a : Data n p m K}
attribute [local irreducible] Pencil.rank

open RightBasis
open UniformMM (Array2 graph)
open UniformMM.Emission
variable {α β : Type} {h f : K → ℕ}

private theorem bind {x y : Run α} {u v : α → Run β} (hx : Same x y)
    (hy : ∀ a, Same (u a) (v a)) : Same (x.bind u) (y.bind v) := by
  unfold Run.bind
  rw [hx.val,hx.work]
  exact ⟨(hy _).val,congrArg (_+·) (hy _).work⟩

private theorem collect_same {x y : Fin n → Run α} (h : ∀ i, Same (x i) (y i)) :
    Same (collect x) (collect y) := by
  suffices ∀ k, ∀ hk : k ≤ n, Same (fill x k hk) (fill y k hk) from this n le_rfl
  intro k
  induction k with
  | zero => exact fun _ => Same.refl _
  | succ k ih =>
    intro hk
    rw [fill,fill]
    exact bind (ih _) fun _ => bind (h _) fun _ => Same.refl _

private theorem cells_same {x y : Cell n p → Run α} (h : ∀ i, Same (x i) (y i)) :
    Same (cells x) (cells y) := by
  unfold cells
  split
  next hp =>
    suffices ∀ k, ∀ hk : k ≤ n*p, Same (walk x hp k hk) (walk y hp k hk) from
      bind (this _ _) fun _ => Same.refl _
    intro k
    induction k with
    | zero => exact fun _ => Same.refl _
    | succ k ih =>
      intro hk
      rw [walk,walk]
      exact bind (ih _) fun _ => bind (h _) fun _ => Same.refl _
  exact Same.refl _

omit [DecidableEq K] in
private theorem prepare_same (a : Data n p m K) (v : Book m) :
    Same (prepare h a v) (prepare f a v) := by
  refine bind ?_ (fun _ => Same.refl _)
  apply collect_same
  intro i
  refine bind (Same.refl _) (fun _ => ?_)
  apply cells_same
  exact fun _ => ⟨rfl,rfl⟩

private theorem report_same (X : Array2 K n p) (B : Config) (d : ℕ) :
    Same (UniformElim.report B d h X) (UniformElim.report B d f X) := by
  let r := UniformElim.labeled B d n p
  let y := UniformElim.report B d h X
  let z := UniformElim.report B d f X
  obtain ⟨ha,hb,_⟩ := UniformMM.Tape.agrees h r.tape X
  obtain ⟨hf,hg,_⟩ := UniformMM.Tape.agrees f r.tape X
  obtain ⟨hv,hw⟩ := Code.run_same r.code h f (graph X)
  have he : ((y.val.1.1, graph y.val.1.2), y.val.2.1.get, y.val.2.2.get) =
      ((z.val.1.1, graph z.val.1.2), z.val.2.1.get, z.val.2.2.get) := ha.trans (hv.trans hf.symm)
  simp only [Prod.mk.injEq] at he
  refine ⟨Prod.ext (Prod.ext he.1.1 ?_) (Prod.ext ?_ ?_),
    congrArg (r.work + ·) (hb.trans (hw.trans hg.symm))⟩
  · ext i hi j hj
    exact congrArg (fun x : Matrix (Fin p) (Fin n) K => x ⟨i,hi⟩ ⟨j,hj⟩) he.1.2
  · ext i hi
    exact congrFun he.2.1 ⟨i,hi⟩
  · ext j hj
    exact congrFun he.2.2 ⟨j,hj⟩

private theorem reduce_same (a : Data n p m K) (v : Book m) :
    Same (reduce B h a v) (reduce B f a v) :=
  bind (prepare_same ..) fun _ => bind (report_same ..) fun _ => Same.refl _

private theorem batches_same (a : Data n p m K) (B : Config) :
    Same (batches B h a) (batches B f a) := by
  suffices ∀ t k, ∀ hk : k ≤ m, ∀ v : Book m,
      Same (loop B h a t k hk v) (loop B f a t k hk v) from
    bind (Same.refl _) (this _ _ _)
  intro t
  induction t with
  | zero => exact fun _ _ _ => Same.refl _
  | succ t ih =>
    intro k hk v
    rw [loop,loop]
    split
    · exact Same.refl _
    refine bind (Same.refl _) fun _ => bind ?_ (ih _ _)
    exact bind (Same.refl _) (reduce_same _)

omit [DecidableEq K] in
private theorem blank_same (n p : ℕ) : Same (blank h n p) (blank f n p) :=
  by
    unfold blank tabulate
    refine bind ?_ fun _ => Same.refl _
    apply collect_same
    intro i
    refine bind ?_ fun _ => Same.refl _
    exact collect_same fun _ => ⟨rfl,rfl⟩

omit [DecidableEq K] in
private theorem pack_same (a : Data n p m K) (v : Book m) (d : ℕ) :
    Same (pack h a v d) (pack f a v d) :=
  bind (blank_same ..) fun _ => bind (blank_same ..) fun _ => Same.refl _

theorem resize_same (a : Data n p m K) (B : Config) {q r : Runner n p K}
    (hqr : ∀ d x, Same (q d x) (r d x)) :
    Same (run B h a q) (run B f a r) := by
  unfold run
  refine bind (Same.refl _) fun _ => ?_
  split
  · exact hqr ..
  exact bind (batches_same ..) fun v => bind (pack_same ..) fun _ =>
    bind (hqr ..) fun _ => Same.refl _

end Rank2.UniformResult
