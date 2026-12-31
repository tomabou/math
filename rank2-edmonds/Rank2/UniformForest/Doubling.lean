import Rank2.UniformForest.Ancestor

/-! Materialize all ancestor levels as vectors. Runtime dimensions
come from the charged binary length calculation. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Navigation
open Forest Products PathCode

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}


open OnlineLocal (price)

def up (a : Fin m → Fin m) : ℕ → Run (Vector (Fin m) m)
  | 0 => fill (fun i => .step (a i) 24)
  | k+1 =>
    pass (up a k) fun v =>
      fill (fun i => .step (v.get (v.get i)) 24)

theorem up_ok (a : Fin m → Fin m) (k : ℕ) :
    Post (up a k) ((k+1)*(fillW m 24+4)) 0 (fun d => d.get = above a k) := by
  induction k with
  | zero =>
    simp only [up,zero_add,one_mul]
    exact (fill_ok (f:=fun i => Run.step (a i) 24) (P:=fun i t => t=a i)
      (w:=24) (b:=0) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)).imp
      (fun _ h => funext h) |>.mono (Nat.le_add_right _ _) le_rfl
  | succ k ih =>
    rw [up,Nat.succ_mul]
    refine (ih.pass (w':=fillW m 24) (b':=0) ?_).mono (by omega) le_rfl
    intro v hv
    refine (fill_ok (f:=fun i => Run.step (v.get (v.get i)) 24)
      (P:=fun i t => t=v.get (v.get i)) (w:=24) (b:=0)
      (fun _ => ⟨rfl,le_rfl,le_rfl⟩)).imp ?_
    intro d hd
    funext i
    rw [hd,hv,above]

abbrev Ladder (m t : ℕ) := Vector (Vector (Fin m) m) t

def table (a : Fin m → Fin m) (t : ℕ) : Run (Ladder m t) :=
  fill (fun i => up a i.val)

def ladderW (m t : ℕ) := fillW t (t*(fillW m 24+4))

theorem table_ok (a : Fin m → Fin m) (t : ℕ) :
    Post (table a t) (ladderW m t) 0 (fun y =>
      ∀ i, (y.get i).get = above a i.val) :=
  fill_ok (f:=fun i : Fin t => up a i.val) (w:=t*(fillW m 24+4)) (b:=0)
    (P:=fun i r => r.get = above a i.val)
    (fun i => (up_ok a i.val).mono (Nat.mul_le_mul_right _ i.isLt) le_rfl)

structure Lifts (m : ℕ) where
  size : ℕ
  exact : size = levels m
  files : Ladder m size

def Lifts.read (r : Lifts m) (i : Fin (levels m)) : Fin m → Fin m :=
  (r.files.get (i.cast r.exact.symm)).get

theorem length_eq (m : ℕ) : (OnlineLocal.Layers.binary (m+1)).val+1 = levels m := by
  rw [levels,width,Nat.add_comm 1 m]
  exact congrArg (·+1) (OnlineLocal.Layers.binary_ok _).1

def lift (a : Fin m → Fin m) : Run (Lifts m) :=
  let s := OnlineLocal.Layers.binary (m+1)
  let t := table a (s.val+1)
  ⟨⟨_,length_eq m,t.val⟩,s.work+t.work+16,max s.peak t.peak⟩

def charge (m : ℕ) := price (m+1)+ladderW m (levels m)+16

theorem lift_ok (a : Fin m → Fin m) :
    Post (lift a) (charge m) 0 (fun r => r.read = Forest.Road.result a) := by
  let t := OnlineLocal.Layers.binary (m+1)
  have hs := (OnlineLocal.Layers.binary_ok (m+1)).2
  have ht := table_ok a (t.val+1)
  refine ⟨?_,?_,max_le hs.peak.le ht.peak⟩
  · funext i
    exact ht.val (Fin.cast (length_eq m).symm i)
  · refine (Nat.add_le_add_right (Nat.add_le_add hs.work ht.work) 16).trans_eq ?_
    unfold t
    rw [length_eq]
    rfl

end Navigation
end Rank2.UniformForest
