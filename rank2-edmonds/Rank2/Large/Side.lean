import Rank2.Large.Interface

/-! Composition with additional live data. A loop can replace a single
entry in a table or update a component while preserving the rest of the
state. -/
set_option autoImplicit false
namespace Rank2.Large.Flow
open Run Code
variable {W A B C D : Wire} {K α β I : Type} [Field K] [DecidableEq K]
    {h : K → ℕ} {x : A K} {y : B K} {z : C K} {u : W K}
    {w t H b k c : ℕ} {p : Flow A B α} {a : α}

def pre (p : Flow A B α) (f : Code W A) : Flow W B α :=
  (exec f ()).bind fun _ => p

def post (p : Flow A B α) (f : α → Code B C) : Flow A C α :=
  p.bind fun a => exec (f a) a

def withData (p : Flow A B α) (f : Code W A) (g : α → Code (Both W B) C) : Flow W C α :=
  ((p.pre f).keep).post g

def left (p : Flow A B α) (C : Wire) : Flow (Both A C) (Both B C) α :=
  p.withData .fst fun _ => .pair .snd (.seq .fst .snd)

def right (p : Flow A B α) (C : Wire) : Flow (Both C A) (Both C B) α :=
  p.withData .snd fun _ => .pair (.seq .fst .fst) .snd

theorem Holds.pre (hp : Holds p h x y a w H) {f : Code W A}
    (hf : Meets (f.run h u) x t b) :
    Holds (p.pre f) h u y a (t+w) (max b H) :=
  Holds.bind (exec_spec hf ()) hp

theorem Holds.post (hp : Holds p h x y a w H) {f : α → Code B C}
    (hf : Meets ((f a).run h y) z t b) :
    Holds (p.post f) h x z a (w+t) (max H b) :=
  Holds.bind hp (exec_spec hf a)

theorem Holds.withData (hp : Holds p h x y a w H) {f : Code W A}
    {g : α → Code (Both W B) C}
    (hf : Meets (f.run h u) x t b) (hg : Meets ((g a).run h (u,y)) z k c) :
    Holds (p.withData f g) h u z a (t+w+k) (max (max b H) c) :=
  ((hp.pre hf).keep).post hg

theorem Holds.left (hp : Holds p h x y a w H) (z : C K) :
    Holds (p.left C) h (x,z) (y,z) a w H := by
  have hf : Meets ((Code.fst : Code (Both A C) _).run h (x,z)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (hp.withData (g := fun _ => .pair .snd (.seq .fst .snd)) hf
    (k := 0) (c := 0) (z := (y,z)) ⟨rfl,le_rfl,le_rfl⟩).weaken (w' := w) (b' := H) (by omega) (by omega)

theorem Holds.right (hp : Holds p h x y a w H) (z : C K) :
    Holds (p.right C) h (z,x) (z,y) a w H := by
  have hf : Meets ((Code.snd : Code (Both C A) _).run h (z,x)) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (hp.withData (g := fun _ => .pair (.seq .fst .fst) .snd) hf
    (k := 0) (c := 0) (z := (z,y)) ⟨rfl,le_rfl,le_rfl⟩).weaken (w' := w) (b' := H) (by omega) (by omega)

variable [Fintype I] [DecidableEq I]

def cell (i : I) (p : Flow A A α) : Flow (Table I A) (Table I A) α :=
  p.withData (.atIdx .arg i) (fun _ => .write .fst (.addr i) .snd)

theorem Holds.cell {p : Flow A A α} {i : I} {v : I → A K}
    (hp : Holds p h (v i) x a w H) :
    Holds (Flow.cell i p) h v (Function.update v i x) a (w+4) H := by
  have hf : Meets ((Code.atIdx .arg i : Code (Table I A) _).run h v) (v i) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (hp.withData (g := fun _ => .write .fst (.addr i) .snd) hf
    (k := 2) (c := 0) (z := Function.update v i x) ⟨rfl,le_rfl,le_rfl⟩).weaken (w' := w+4) (b' := H)
      (by omega) (by omega)

end Rank2.Large.Flow
