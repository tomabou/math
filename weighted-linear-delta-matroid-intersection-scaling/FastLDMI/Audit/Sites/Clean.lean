import FastLDMI.Audit.Sites.Fresh
import FastLDMI.Arms.TJ.Seed.Fresh

/-!
Use both list handles in the two nested scans. A normalization keeps
the row pointer even if the new normal is a coordinate vector. It uses
the same elementary loops `Scan.outer` and `Scan.first` as in the
single-site charge certificate.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable {D : Finset V} {X : Label V K} {P : List (Label V K)} {l : List V}

def substitute (D : Finset V) (X : Label V K) : Measured (Label V K) :=
  let t := Audit.Scan.first D X.pivot X.rows
  ⟨⟨X.rows, t.result, Star.unitVec K t.result⟩,
    steps [.read,.read,.jump,.jump,.write,.write,.read,.write,.write,.write] + t.time⟩

variable [DecidableEq K]

def normalize (B : Matrix V V K) (l : List V) (D : Finset V) (X : Label V K) :=
  let t := Audit.Scan.outer B X.site X.rows l
  let y := substitute D X
  (⟨if t.result then X else y.result,
    steps [.read,.read,.write,.write] + t.time + y.time + steps [.read,.read,.jump,.write]⟩ :
    Measured (Label V K))

theorem normalize_at (B : Matrix V V K) (l : List V) (D : Finset V) (X : Label V K) :
    (normalize B l D X).result.rows = X.rows := by
  simp only [normalize]
  split <;> rfl

theorem normalize_exact (p : l = order d s) (e : Ready d X.rows) :
    let w := normalize B l D X
    let q := Seed.normalize d B s D X.site
    w.result.site = q.result ∧ w.time = q.time := by
  have e' : X.rows = order d X.site.zone := e
  subst l
  rw [← Audit.Scan.normalize_exact]
  dsimp only [normalize,Audit.Scan.normalize,Audit.Scan.check,Audit.Scan.substitute,substitute]
  rw [← e']
  split <;> exact ⟨rfl,rfl⟩

def clean (B : Matrix V V K) (l : List V) (D : Finset V) :
    List (Label V K) → Measured (List (Label V K))
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | X::P =>
    let v := normalize B l D X
    let r := clean B l D P
    ⟨v.result::r.result,steps [.read,.jump,.read,.write,.write,.write]+v.time+r.time⟩

theorem clean_exact (p : l = order d s) (e : Named d P) :
    let w := clean B l D P
    Named d w.result ∧ project w.result = Seed.cleaned d B s D (project P) ∧
      w.time = Seed.charge d B s D (project P) := by
  induction P with
  | nil => exact ⟨by simp [Named,clean],rfl,rfl⟩
  | cons X P ih =>
    obtain ⟨a,b⟩ := Named.cons.mp e
    obtain ⟨y,z,t⟩ := ih b
    obtain ⟨i,j⟩ := normalize_exact (B:=B) (D:=D) p a
    simp only [clean,Named.cons,normalize_at,project,List.map_cons,
      i,j,Seed.charge,Seed.cleaned] at z t ⊢
    exact ⟨⟨a,y⟩,congrArg (List.cons _) z,congrArg (_+·) t⟩

end FastLDMI.Audit.Sites
