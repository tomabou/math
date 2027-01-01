import RBuild
import UGrid

/-! # Realizing the two grid constructions

The current prefix occupies one buffer. Its length distinguishes
the literal first entry from later entries. In the latter case a
single lookup at length minus one supplies the left operand.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

variable {E : Type} {γ : Env E} {q n : E → ℕ} {first a : E → Slot}

private theorem grid_empty (x : Slot) (f : Slot → Job Slot)
    {k : ℕ} (v : Vector Slot k) (h : k = 0) :
    Job.ret x = Job.gridNext x f v := by
  subst k
  rfl

private theorem grid_nonempty (x : Slot) (f : Slot → Job Slot)
    {k : ℕ} (v : Vector Slot k) (h : k - 1 < k) :
    f v[k-1] = Job.gridNext x f v := by
  cases k with
  | zero => omega
  | succ k => rfl

private def Makes.gridNext (op : Gate) (hf : Wire γ first) (ha : Wire γ a)
    {v : ∀ w, Vector Slot (n w)} (hv : Reads γ (fun w => buffer wire (v w))) :
    Makes γ (fun w =>
      Job.gridNext (first w) (fun x => Job.gate op x (a w) Job.ret) (v w)) (fun _ => wire) := by
  refine Makes.ifCases _ (hv.size.eq (Num.lit 0)) ?_ ?_
  · intro D δ σ s h
    refine (Makes.pure (R := fun _ => wire) (x := fun w => first (σ w)) (hf.sub s)).congr ?_
    exact fun w => grid_empty _ _ _ (of_decide_eq_true (h w))
  · intro D δ σ s h
    have pos (w : D) : n (σ w) - 1 < n (σ w) := by
      have nz := of_decide_eq_false (h w)
      omega
    have last : Wire δ (fun w => (v (σ w))[n (σ w)-1]'(pos w)) :=
      (hv.sub s).lookup ((hv.size.sub s).minus (Num.lit 1)) (fun w _ z => z.2 ⟨_,pos w⟩)
    exact (Makes.gate op last (ha.sub s)).congr (fun w =>
      grid_nonempty (first (σ w)) (fun x => Job.gate op x (a (σ w)) Job.ret) (v (σ w)) (pos w))

private theorem buffer_cast {k m : ℕ} (v : Vector Slot k) (e : k = m)
    {d : Word} (h : buffer wire v d) : buffer wire (e ▸ v : Vector Slot m) d := by
  subst m
  exact h

private def Makes.gridBuild (op : Gate) (hq : Num γ q) (hf : Wire γ first)
    (ha : Wire γ a) :
    Makes γ (fun w =>
      Job.gridBuild (q w) (first w) (fun x => Job.gate op x (a w) Job.ret) (q w))
      (fun _ => buffer wire) := by
  refine Makes.loop (Y := fun w k => Fill Slot (q w) k)
    (fun w k v => Job.gridForwardBuild (q w) (first w)
      (fun x => Job.gate op x (a w) Job.ret) k v.data v.size)
    (fun _ _ => Fill.image wire) hq
    (fun w => ⟨0,Vector.emptyWithCapacity _,Nat.zero_add _⟩) (Reads.empty q) ?_ ?_
  · intro D δ σ _ v hv
    simp only [Job.gridForwardBuild]
    refine Makes.pure (hv.weaken ?_)
    exact fun w _ h => buffer_cast (v w).data (v w).size h
  · intro D δ σ s k _ v hv
    simp only [Job.gridForwardBuild]
    refine Begin.start ?_
    have buf : Reads δ (fun w => buffer wire (v w).data) := hv
    refine Part.bind (Makes.gridNext op (hf.sub s) (ha.sub s) buf) ?_
    intro T τ ρ t z hz
    refine Part.bind (Makes.save (buf.sub t) hz) ?_
    intro U υ lam l y hy
    refine Part.resume (fun w => ⟨_,y w,by have := (v (ρ (lam w))).size; omega⟩) hy ?_
    exact fun _ => rfl

private def Makes.grid (op : Gate) (hq : Num γ q) (hf : Wire γ first)
    (ha : Wire γ a) :
    Makes γ (fun w => Job.grid (q w) (first w) (fun x => Job.gate op x (a w) Job.ret))
      (fun _ => vec wire) := by
  unfold Job.grid
  refine (Makes.gridBuild op hq hf ha).bind ?_
  intro D δ σ _ x hx
  exact Makes.pure (hx.weaken (fun _ _ hv i => hv.2 i))

def Makes.rationalGrid (hq : Num γ q) :
    Makes γ (fun w => Job.rationalGrid (q w)) (fun _ => vec wire) :=
  Makes.grid .add hq Wire.zero Wire.one

def Makes.powerGrid (hq : Num γ q) (ha : Wire γ a) :
    Makes γ (fun w => Job.powerGrid (q w) (a w)) (fun _ => vec wire) :=
  Makes.grid .mul hq Wire.one ha

end SymbolicRank.Indexed
