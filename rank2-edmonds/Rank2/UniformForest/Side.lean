import Rank2.Forest.Facing
import Rank2.Forest.Link
import Rank2.Online.Address

/-! Explicit constant-size orders used at a leaf. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Side
open Forest Forest.Micro Forest.Secant Online Internal
variable {m : ℕ} {J T : Type}

def pair (x y : Fin m) : List (Fin m) :=
  if x < y then [x,y] else if y < x then [y,x] else [x]

theorem pair_eq (x y : Fin m) :
    pair x y = ordered (Finset.univ.filter fun i => pairMask x y i) := by
  have hs : (pair x y).Pairwise (fun i j => Address.key i < Address.key j) := by
    change (pair x y).Pairwise (fun i j => i.val < j.val)
    rcases lt_trichotomy x y with h | rfl | h
    · simp [pair,h]
    · simp [pair]
    simp [pair,not_lt_of_ge h.le,h]
  apply List.Perm.eq_of_pairwise' (hs.imp (fun h => h.le))
    ((pairwise_ordered _).imp (fun h => h.le))
  have hd : (pair x y).Nodup := by
    apply hs.imp
    exact fun {a b} h e => (ne_of_lt h) (congrArg Address.key e)
  apply (List.perm_ext_iff_of_nodup hd (nodup_ordered _)).mpr
  intro i
  rcases lt_trichotomy x y with h | rfl | h
  · simp [pair,h,pairMask]
  · simp [pair,pairMask]
  simp [pair,h,not_lt_of_ge h.le,pairMask,or_comm]

def faces (rows : List (Fin m)) (parent : Fin m → Fin m) (inside : Bool)
    (i j : Fin m) : List (Face m) :=
  if inside then [] else
  (rows.flatMap fun k => [(k,k),(parent k,k),(k,parent k)]).flatMap fun (s,r) =>
    options.map fun a => ⟨i,j,s,r,a.1,a.2.1,a.2.2.1,a.2.2.2⟩

theorem faces_eq {B : Support m} (u : Tree B) (i j : Fin m) :
    faces (ordered (Finset.univ.filter fun k => B k)) u.parent (B j) i j =
      Micro.side u i j := rfl

def localSide (e : Link m) (i j : Fin m) :=
  faces (pair e.i e.j) (fun _ => e.j) (decide (j=e.i ∨ j=e.j)) i j

theorem localSide_eq (e : Link m) (i j : Fin m) :
    localSide e i j = Micro.side e.tree i j := by
  rw [localSide,pair_eq]
  rfl

def request (c e : J) (u : Face m) : Request m J T := Face.request c e u

theorem request_eq (c e : J) (u : Face m) :
    request (T:=T) c e u = Face.request c e u := rfl

end Rank2.UniformForest.Side
