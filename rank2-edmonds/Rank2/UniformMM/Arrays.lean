import Rank2.UniformMM.Compile
import Rank2.UniformMM.Execute

/-! Actual array interface. Construction and execution charges are added
in the returned result. All matrix values in the running code are vectors. -/
set_option autoImplicit false
namespace Rank2.UniformMM

abbrev Array2 (K : Type) (h w : ℕ) := Vector (Vector K w) h

variable {K : Type} {h w q n u H : ℕ}

def graph (A : Array2 K h w) : Matrix (Fin h) (Fin w) K :=
  Matrix.of fun i j => (A.get i).get j

variable [Field K] [DecidableEq K]

def perform (p : Product h w q) (f : K → ℕ) (A : Array2 K h q) (B : Array2 K q w) :
    Run (Array2 K h w) :=
  let y := p.tape.exec f (A,B)
  ⟨y.val, p.work + y.work, y.peak⟩

def Config.run (C : Config) (n : ℕ) (f : K → ℕ) (A : Array2 K h q) (B : Array2 K q w) :
    Run (Array2 K h w) :=
  perform (C.build n h w q) f A B

/-- Plain multiplication can also be run with the height instrument turned off. -/
def Config.multiply (C : Config) (n : ℕ) (A : Array2 K h q) (B : Array2 K q w) :
    Array2 K h w :=
  (C.run n (fun _ => 0) A B).val

theorem perform_valid {g : Gauge K} {d e} {b c : ℕ} {p : Product h w q}
    (hp : MM.Valid p.code u H) {A : Array2 K h q} {B : Array2 K q w}
    (ha : Panel g d b (graph A)) (hb : Panel g e c (graph B)) :
    let s := perform p (height g) A B
    graph s.val = graph A * graph B ∧ s.work ≤ p.work + u ∧ s.peak ≤ b+c+H+2 ∧
      Panel g (d*e) (b+c+H) (graph s.val) := by
  have hg := Tape.agrees (height g) p.tape (A,B)
  obtain ⟨hv, hw, hh⟩ := hg
  obtain ⟨⟨hm, ht, hy⟩,ho⟩ := hp K g ha hb
  have hs : graph (perform p (height g) A B).val = graph A * graph B :=
    hv.trans hm
  exact ⟨hs,Nat.add_le_add_left (hw.le.trans ht) _,hh.le.trans hy,hs.symm ▸ ho⟩

theorem run_same (C : Config) (n : ℕ) (A : Array2 K h q) (B : Array2 K q w)
    (f g : K → ℕ) :
    (C.run n f A B).val = (C.run n g A B).val ∧
    (C.run n f A B).work = (C.run n g A B).work := by
  let p := C.build n h w q
  obtain ⟨a,b,_⟩ := Tape.agrees f p.tape (A,B)
  obtain ⟨u,v,_⟩ := Tape.agrees g p.tape (A,B)
  obtain ⟨ha,hb⟩ := Code.run_same p.code f g (graph A,graph B)
  refine ⟨?_,congrArg (p.work + ·) (b.trans (hb.trans v.symm))⟩
  have he : graph (C.run n f A B).val = graph (C.run n g A B).val :=
    a.trans (ha.trans u.symm)
  ext i hi j hj
  exact congrArg (fun M : Matrix (Fin h) (Fin w) K => M ⟨i,hi⟩ ⟨j,hj⟩) he

end Rank2.UniformMM
