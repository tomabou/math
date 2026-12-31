import Rank2.Online.Address
import Rank2.Internal.FuseTest
import Rank2.Internal.SeatVisit
import Rank2.Probe.Feed

/-! An axis of the solution space is obtained by comparing a
representative to the specified root. For a small restriction it
suffices to construct the part on the occupied positions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Lens.Mask
open Large Large.Flow Layout Layout.Seat Finset
open Internal (Cost)
variable {m q d h k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {R : Route m} {s : Layout m q} {g : Gauge K} {e i j : Line m}
  {W : Wire} {V : Wire} {x : W K} {p : Code W (Flat.Weights m)}


def select (R : Route m) (e : Line m) : List (Line m) → Flow W W (Line m → Bool)
  | [] => ret (fun _ => false)
  | i::L =>
    let a := select R e L
    test (Fuse.equal (R.root i) e) (a.map fun f => Function.update f i true) a

def testAt (R : Route m) (e : Line m) (L : List (Line m)) (i : Line m) : Bool :=
  decide (i ∈ L ∧ R.root i = e)

theorem select_ok (g : Gauge K) (x : W K) (R : Route m) (e : Line m) (L : List (Line m)) :
    Holds (select R e L) (height g) x x (testAt R e L) (9*L.length) 0 := by
  induction L with
  | nil =>
    have he : testAt R e [] = fun _ => false := by funext i;simp [testAt]
    rw [he,select]
    exact ret_spec ..
  | cons i L ih =>
    have ht := Fuse.equal_ok g x (R.root i) e
    rw [select,List.length_cons]
    by_cases hi : R.root i = e
    · have he : testAt R e (i::L) = Function.update (testAt R e L) i true := by
        funext a;by_cases ha : a = i <;> simp [testAt,ha,hi]
      rw [he]
      exact (test_yes (ht.yes hi) (ih.map _)).weaken (by omega) le_rfl
    have he : testAt R e (i::L) = testAt R e L := by
      funext a;by_cases ha : a = i <;> simp [testAt,ha,hi]
    rw [he]
    exact (test_no (ht.no hi) ih).weaken (by omega) le_rfl

def full (R : Route m) (e : Line m) : Flow W W (Line m → Bool) :=
  select R e (Online.ordered Finset.univ)

theorem full_ok (g : Gauge K) (x : W K) (R : Route m) (e : Line m) :
    Holds (full R e) (height g) x x (rule R e) (18*m) 0 := by
  have he : testAt R e (Online.ordered Finset.univ) = rule R e := by funext i;simp [testAt,rule]
  have ht := select_ok g x R e (Online.ordered Finset.univ)
  rw [he] at ht
  exact ht.weaken (by simp [Line];omega) le_rfl

def limited (s : Layout m q) (R : Route m) (e : Line m) : Flow W W (Line m → Bool) :=
  (Seat.list s).bind fun L => select R e (L.map (source s))

def bits (s : Layout m q) (R : Route m) (e : Line m) :=
  testAt R e ((positions s).map (source s))

theorem limited_ok (g : Gauge K) (x : W K) (s : Layout m q) (R : Route m) (e : Line m) :
    Holds (limited s R e) (height g) x x (bits s R e) (26*q) 0 := by
  have hu := select_ok g x R e ((positions s).map (source s))
  have ht := (Seat.list_ok g x s).bind (f:=fun L => select R e (L.map (source s))) hu
  exact ht.weaken (by rw [List.length_map]; have := length_le s;omega) le_rfl

theorem bits_eq {i : Fin m} {u : Fin q} (a : Fin 2) (hs : s.slot u = some i) :
    bits s R e (i,a) = rule R e (i,a) := by
  let t : Position s := ⟨(u,a),by simp [hs]⟩
  have ht : source s t = (i,a) := by simp [source,t,hs]
  have hu : (i,a) ∈ (positions s).map (source s) :=
    List.mem_map.mpr ⟨t,mem_positions _ _,ht⟩
  simp [bits,testAt,hu,rule]

end Rank2.Local.Lens.Mask
