import UTinyProgress
import UNet

/-!
# Views and field tests for a local network

Restriction is a view of the parent arrays. In the search, coordinates
of a probe are accessed only on the restricted set. Each interaction
takes exactly three two-term dot products.
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform
open ShortProbe

variable {I F : Type}

def Network.cut (r : Network I) (T : I → Prop) : Network (Subtype T) where
  coeff := Matrix.of fun i j => r.coeff (i.1.val,i.2) (j.1.val,j.2)
  out := fun i => r.out (i.1.val,i.2)
  inp := fun i => r.inp (i.1.val,i.2)

namespace Job

def tinyLive (r : Network I) (o : Bool) (i : I) : Job Bool := do
  let a ← nz (if o then r.out (i,false) else r.inp (i,false))
  let b ← nz (if o then r.out (i,true) else r.inp (i,true))
  pure (a || b)

def tinyDot (a b x y : Slot) : Job Slot := do
  let ax ← mul a x
  let by' ← mul b y
  add ax by'

def tinyH (r : Network I) (i j : I) : Job Slot := do
  let a ← tinyDot (r.coeff (i,false) (j,false)) (r.coeff (i,false) (j,true))
    (r.inp (j,false)) (r.inp (j,true))
  let b ← tinyDot (r.coeff (i,true) (j,false)) (r.coeff (i,true) (j,true))
    (r.inp (j,false)) (r.inp (j,true))
  tinyDot (r.out (i,false)) (r.out (i,true)) a b

def tinyHnz (r : Network I) (i j : I) : Job Bool := do
  let h ← tinyH r i j
  nz h

end Job

variable [Field F] [Height F] {s : Tape F} {b L : ℕ}

theorem Tape.Vec.restrictTo {z : I → Slot} {x : I → F} (hx : s.Vec z x b)
    (T : I → Prop) :
    s.Vec (fun i : Subtype T => z i.val) (fun i => x i.val) b := fun i => hx i.val

variable [DecidableEq I] {r : Network I} {p : SymbolicRank.Net I F}

theorem Tape.Vec.probe {G : Fin 42 → Slot} {g : Fin 42 → F}
    (hg : s.Vec G g L) (l : List (Pair I)) :
    s.Vec (vector 0 G l) (vector 0 g l) (L+1) := by
  intro i
  unfold vector
  induction l with
  | nil => exact s.zero.mono (by omega)
  | cons a l ih =>
    rcases a with ⟨j,t⟩
    by_cases eq : i = j
    · rw [pick,pick,if_pos eq,if_pos eq]
      exact (hg t).mono (by omega)
    · rw [pick,pick,if_neg eq,if_neg eq]
      exact ih

theorem Tape.Net.cut (hp : s.Net r p b) (T : I → Prop) [Fintype (Subtype T)] :
    s.Net (r.cut T) (p.cut T) b := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,t⟩
    apply (hp.coeff (i.val,a) (j.val,t)).congr
    change entryV (p.C (ins j.val (if t then f F else e F))) (i.val,a) =
      entryV (trim T (p.C (mount T (ins j (if t then f F else e F))))) (i,a)
    rw [mount_ins]
    rfl
  · rintro ⟨i,a⟩
    apply (hp.out (i.val,a)).congr
    change p.a (ins i.val (if a then f F else e F)) =
      p.a (mount T (ins i (if a then f F else e F)))
    rw [mount_ins]
  · exact fun i => hp.inp (i.1.val,i.2)

namespace Checks
variable [DecidableEq F]

theorem tinyLive (hp : s.Net r p b) (o : Bool) (i : I) (H : ℕ) :
    Checks s (Job.tinyLive r o i) 8 H (fun _ t => t = true ↔ p.Live o i) := by
  unfold Job.tinyLive
  refine (nz (hp.channel o i false) H).bind' (d := 4) le_rfl le_rfl ?_
  intro t h x hx
  refine (nz ((hp.use h).channel o i true) H).bind' (d := 0) le_rfl le_rfl ?_
  intro u _ y hy
  exact done (by simp only [Bool.or_eq_true,hx,hy,Net.live_iff,Bool.exists_bool])

omit [DecidableEq I] in
theorem tinyDot {a b' x y : Slot} {v w z t : F}
    (ha : s.Val a v L) (hb : s.Val b' w L) (hx : s.Val x z b) (hy : s.Val y t b) :
    Checks s (Job.tinyDot a b' x y) 18 (2*L+2*b+3)
      (fun u i => u.Val i (v*z+w*t) (2*L+2*b+3)) := by
  unfold Job.tinyDot
  refine (mul ha hx).bind' (d := 12) le_rfl (by omega) ?_
  intro u h i a'
  refine (mul (hb.use h) (hy.use h)).bind' (d := 6) le_rfl (by omega) ?_
  intro _ k j b''
  exact ((add (a'.use k) b'').mono le_rfl (by omega)).map fun _ _ _ v => v.mono (by omega)

theorem tinyH (hp : s.Net r p b) (i j : I) :
    Checks s (Job.tinyH r i j) 54 (10*b+9) (fun t z => t.Val z (p.H i j) (10*b+9)) := by
  unfold Job.tinyH
  have part (k : Bool) :=
    tinyDot (hp.coeff (i,k) (j,false)) (hp.coeff (i,k) (j,true))
      (hp.inp (j,false)) (hp.inp (j,true))
  refine (part false).bind' (d := 36) le_rfl (by omega) ?_
  intro t h a v
  have hp' := hp.use h
  refine (tinyDot (hp'.coeff (i,true) (j,false)) (hp'.coeff (i,true) (j,true))
    (hp'.inp (j,false)) (hp'.inp (j,true))).bind' (d := 18) le_rfl (by omega) ?_
  intro u k a' w
  have hp'' := hp'.use k
  refine ((tinyDot (hp''.out (i,false)) (hp''.out (i,true)) (v.use k) w).mono
    le_rfl (by omega)).map ?_
  intro _ _ _ y
  exact (y.mono (by omega)).congr (p.H_coordinates i j).symm

theorem tinyHnz (hp : s.Net r p b) (i j : I) :
    Checks s (Job.tinyHnz r i j) 58 (10*b+9) (fun _ a => a = true ↔ p.H i j ≠ 0) := by
  unfold Job.tinyHnz
  exact (tinyH hp i j).bind' (d := 4) le_rfl le_rfl fun _ _ _ a => nz a _

end Checks
end SymbolicRank.Uniform
