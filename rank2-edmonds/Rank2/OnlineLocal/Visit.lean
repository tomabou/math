import Rank2.OnlineLocal.Contact
import Rank2.OnlineLocal.Free
import Rank2.Cued.Visit

/-! A single visit, including the lookup of the stored trail and
the charged update of the ownership table after a contact. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Visit
open Online Local Local.Round Forest
variable {m k d c b : ℕ} {I α : Type} {W A : Wire} {view : α → I} {p : Watch A I}

@[macro_inline] def leftInput (f : FF' p view c b) (W : Wire) :
    FF' (focus (.fst (B:=W)) p) view c (b+9) := by
  let x := (FF'.after (EC.fst (B:=W)) f).retain
  exact (x.bind (next:=view) (b':=2)
    (q:=fun i => Flow.send (V:=fun _ : I => Both A W) i .fst)
    (fun i => FF'.send (view:=view) (V:=fun _ : I => Both A W) i EC.fst)).pad (b:=b+9) (by omega)

def hitFee (m k c : ℕ) := contactFee m k c + Register.fee m + searchFee m
def hitExtra (m b : ℕ) :=
  contactExtra m b+9+(logCost m+(price m+22+1)+1+1)+1 + (price m+20)+1

def hitAt (e : Device d m k c b) (u : Records m) (s : Register m)
    (i : Fin m) (t : Path m) (j r : Fin m) :
    FF' (hit e.spec u.spec s.spec i t.spec j r) Register.spec (hitFee m k c) (hitExtra m b) := by
  let V := s.saved.fetch Register.blank j
  have hc : Charge V (price m+20) := s.saved.fetch_cost _ _
  refine FF'.charge (a:=contactExtra m b+9+(logCost m+(price m+22+1)+1+1)+1) V hc ?_
  let x := (leftInput (contactAt e u i j r t V.val) (Owners m)).mono
    (c':=hitFee m k c) (by unfold hitFee;omega) le_rfl
  let y := (colorAt d V.val.area 0).mono (d:=hitFee m k c) (by unfold hitFee;omega) le_rfl
  unfold hit
  refine FF'.bind x (next:=Register.spec) (b':=logCost m+(price m+22+1)+1+1) (fun f => ?_)
  let z := (logAt d s f).mono (d:=hitFee m k c) (by unfold hitFee;omega) le_rfl
  exact (z.afterBy (f:=fun _ => color d V.val.area.view 0) (fun _ => y)).forest

def visitFee (m k c b : ℕ) :=
  advanceCost m (k^2) c b + searchFee m + freeFee m (k^2) c + hitFee m k c
def visitExtra (m b : ℕ) :=
  2+12+(18+(freeExtra m b + hitExtra m b)+1)+1

def visitAt (e : Device d m k c b) (u : Records m) (s : Register m)
    (i : Fin m) (P : Bag (Fin m)) :
    FF' (visitFrom e.spec u.spec s.spec i P.view) Register.spec
      (visitFee m k c b) (visitExtra m b) := by
  let t := visitFee m k c b
  have h₁ : advanceCost m (k^2) c b ≤ t := by unfold t visitFee;omega
  have h₂ : searchFee m ≤ t := by unfold t visitFee;omega
  have h₃ : freeFee m (k^2) c ≤ t := by unfold t visitFee;omega
  have h₄ : hitFee m k c ≤ t := by unfold t visitFee;omega
  let x := (first (expandAt e u.route i (k^2) (Path.start P)) (Owners m)).mono h₁ le_rfl
  unfold visitFrom
  rw [←Path.start_spec]
  refine FF'.bind x (next:=Register.spec) (b':=18+(freeExtra m b + hitExtra m b)+1)
    (fun p => ?_)
  let z := (searchAt d p.area).mono h₂ le_rfl
  refine FF'.split z (view:=Register.spec) (b:=freeExtra m b + hitExtra m b)
    (fun _ => ?_) (fun j => ?_)
  · exact (freeAt e u s i p).mono h₃ (Nat.le_add_right ..)
  · exact (hitAt e u s i p j.1 j.2).mono h₄ (Nat.le_add_left ..)

end Rank2.OnlineLocal.Visit
