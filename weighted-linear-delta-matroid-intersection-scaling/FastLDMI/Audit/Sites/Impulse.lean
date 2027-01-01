import FastLDMI.Audit.Sites.Guard
import FastLDMI.Audit.Sites.KeyFinish

/-!
The unit query row used during pin registration requires writes only
at local addresses. Passing arbitrary stale contents therefore yields
the same chosen address with the exact same operation charge. This
applies also to the wrapped engine, which performs in-place edits.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Coat
variable {l : List V} {M : Mask V} {bit : V → Bool} {D : Finset V} {u : V → V}
    {E : TF.Engine V K}

def localUnit (old : V → K) (i : V) : List V → Measured (V → K)
  | [] => ⟨old,steps [.read,.jump,.write]⟩
  | j::l =>
    let a := localUnit old i l
    ⟨Function.update a.result j (if j = i then 1 else 0),
      a.time+steps [.read,.jump,.read,.read,.jump,.read,.write,.jump]⟩

theorem localUnit_exact (old : V → K) (i : V) (l : List V) :
    let q := localUnit old i l
    let p := Coat.unit K i l
    q.time = p.time ∧ AgreeRows l q.result p.result := by
  induction l with
  | nil => exact ⟨rfl,by simp [AgreeRows]⟩
  | cons j l ih =>
    simp only [localUnit,Coat.unit,ih.1,true_and]
    intro k e
    by_cases y : k = j
    · subst k; simp
    rw [Function.update_of_ne y,Function.update_of_ne y]
    exact ih.2 _ ((List.mem_cons.mp e).resolve_left y)

variable [DecidableEq K]

def localImpulse (old : V → K) (l : List V) (E : TF.Engine V K) (i : V) : Measured ℕ :=
  let r := localUnit old i l
  let t := E.eval r.result
  let z := Route.first t.result
  ⟨z.result,r.time+t.time+z.time+steps [.read,.read,.jump,.read,.jump,.read,.jump,.write]⟩

theorem localImpulse_exact (v : Reads l.toFinset E) (old : V → K) (i : V) :
    localImpulse old l E i = impulseRows l E i := by
  obtain ⟨a,b⟩ := localUnit_exact old i l
  have e := v _ _ (fun j p => b j (List.mem_toFinset.mp p))
  simp only [localImpulse,impulseRows,a,e]

variable [Fintype V]

theorem wrapImpulse_exact (v : Reads l.toFinset E)
    (y : Test M bit u l D) (mask : ℕ → Bool) (old : V → K) (i : V) :
    localImpulse old l (sleeve M bit u l (Coat.skip mask) E) i =
      impulseRows l (wrapRows l D (Coat.skip mask) E) i := by
  rw [sleeve_exact y]
  exact localImpulse_exact (v.wrap _ _ _ (fun _ _ _ => rfl)) _ _

end FastLDMI.Audit.Sites
