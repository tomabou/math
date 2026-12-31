import Rank2.Large.Flow

/-! Executing continuation blocks in a larger program. -/
set_option autoImplicit false
namespace Rank2.Large.Flow
open Run
variable {W A B C : Wire} {K α β : Type} [Field K] [DecidableEq K]
  {h : K → ℕ} {x : A K} {y : B K} {z : C K} {u : W K}
  {w t H b : ℕ} {p : Flow A B α} {a : α}

def map (p : Flow A B α) (f : α → β) : Flow A B β :=
  p.bind fun a => ret (f a)

theorem Holds.map (hp : Holds p h x y a w H) (f : α → β) :
    Holds (p.map f) h x y (f a) w H := by
  exact Holds.weaken (hp.bind (ret_spec _ _ _)) le_rfl (by omega)

def route (p : Flow A B α) (f : α → Code B C) : Code A C :=
  .seq (.pair .arg .arg) (p.compile (fun a => .seq .snd (f a)))

theorem Holds.route (hp : Holds p h x y a w H) {f : α → Code B C}
    (hf : Meets ((f a).run h y) z t b) :
    Meets ((p.route f).run h x) z (w+t) (max H b) := by
  have he : Meets ((Code.seq .snd (f a)).run h (x,y)) z t b := by
    simpa only [Code.run,Run.bind,Run.pure,Meets,Nat.zero_add,Nat.zero_max] using hf
  have hh := hp (W := A) x (fun a => .seq .snd (f a)) he
  simpa only [Flow.route,Code.run,Run.bind,Run.pure,Meets,Nat.zero_add,Nat.zero_max] using hh

def ignoreOutput (p : Flow A B α) : Flow A A α :=
  p.keep.bind fun a => exec .fst a

theorem Holds.ignoreOutput (hp : Holds p h x y a w H) :
    Holds p.ignoreOutput h x x a w H :=
  Holds.weaken (Holds.bind hp.keep (exec_spec
    (show Meets ((Code.fst : Code (Both A B) A).run h (x,y)) x 0 0
      from ⟨rfl,le_rfl,le_rfl⟩) a)) le_rfl (by omega)

def runOn (p : Flow A B α) (f : Code W A) : Flow W W α :=
  ((exec f ()).bind (fun _ => p)).ignoreOutput

theorem Holds.runOn (hp : Holds p h x y a w H) {f : Code W A}
    (hf : Meets (f.run h u) x t b) :
    Holds (p.runOn f) h u u a (t+w) (max b H) :=
  Holds.ignoreOutput (Holds.bind (exec_spec hf ()) hp)

end Rank2.Large.Flow
