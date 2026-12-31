import Rank2.Union.Book
import Rank2.Large.Test

/-! The two liveness tests and the comparison of representatives are
explicit instructions. Both liveness tests use the original weights.
Representatives are encoded as indices in a universe of size 2m. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Fuse
open Flat Large Large.Flow Code Run
open Internal (Cost Low)
variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {H : Flat m K} {R : Route m} {g : Gauge K} {c : K} {t : Ends m} {d : Change m}
  {i j : Line m} {s : Bool} {L : List (Line m)} {W : Wire}


def index (i : Line m) : ℕ := 2*i.1.val + i.2.val

theorem index_injective : Function.Injective (@index m) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  simp only [index] at he
  apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

def equal (i j : Line m) : Code W Flag :=
  Tests.both (.le (.number (index i)) (.number (index j)))
    (.le (.number (index j)) (.number (index i)))

theorem equal_ok (g : Gauge K) (x : W K) (i j : Line m) :
    Tests (equal i j) (height g) x (i = j) 8 0 :=
  ((Tests.num (index i) (index j) _ _).and
    (Tests.num (index j) (index i) _ _)).iff
      ⟨fun h => index_injective (le_antisymm h.1 h.2),by rintro rfl;exact ⟨le_rfl,le_rfl⟩⟩

def lhs (t : Ends m) : Code (Arg m) Flag := Tests.neg (.isZero (.atIdx .fst t.l))

def rhs (t : Ends m) : Code (Arg m) Flag := Tests.neg (.isZero (prod t))

theorem lhs_ok (hr : Ready g h H t c) :
    Tests (lhs t) (height g) (H.wt,c) (t.l ∈ H.live) 5 (tax m h) :=
  ((Tests.zero (hr.left.get t.l).run).not.iff (hr.valid.nz t.l)).weaken
    le_rfl (ticket _ _).1

theorem rhs_ok (hr : Ready g h H t c) (hs : H.Checks t c s) :
    Tests (rhs t) (height g) (H.wt,c) (t.link = true ∧ t.r ∈ H.live) 6 (tax m h) :=
  ((Tests.zero hr.times.run).not.iff (hs.product hr.valid).symm).weaken
    le_rfl (by unfold tax; omega)

def choose (R : Route m) (t : Ends m) (s : Bool) :
    Flow (Arg m) (Arg m) (Option (Change m)) :=
  test (lhs t)
    (test (rhs t)
      (test (equal (R.root t.l) (R.root t.r))
        (ret (if s then none else some (kill (R.root t.l))))
        (ret (some ⟨R.root t.l,R.root t.r,false⟩)))
      (ret (some (kill (R.root t.l)))))
    (test (rhs t) (ret (some (kill (R.root t.r)))) (ret none))

theorem pick {A : Type} {a b : A} {x : W K} {u v : ℕ} {P : Prop} [Decidable P]
    {p : Code W Flag} {q r : Flow W W A}
    (ht : Tests p (height g) x P w h) (hq : Holds q (height g) x x a u h)
    (hr : Holds r (height g) x x b v h) :
    Holds (test p q r) (height g) x x (if P then a else b) (w+1+max u v) h := by
  by_cases hp : P
  · simp only [hp,ite_true]
    exact (test_yes (ht.yes hp) hq).weaken (by omega) (by omega)
  simp only [hp,ite_false]
  exact (test_no (ht.no hp) hr).weaken (by omega) (by omega)

theorem choose_ok (hr : Ready g h H t c) (hs : H.Checks t c s) :
    Holds (choose H.toRoute t s) (height g) (H.wt,c) (H.wt,c)
      (Local.select H.toRoute t s) 24 (tax m h) := by
  unfold choose Local.select
  have hq (o : Option (Change m)) :=
    (ret_spec (A:=Arg m) o (height g) (H.wt,c)).weaken le_rfl (Nat.zero_le (tax m h))
  have he := (equal_ok (W:=Arg m) g (H.wt,c) (H.root t.l) (H.root t.r)).weaken
    le_rfl (Nat.zero_le (tax m h))
  exact (pick (lhs_ok hr)
    (pick (rhs_ok hr hs) (pick he (hq _) (hq _)) (hq _))
    (pick (rhs_ok hr hs) (hq _) (hq _))).weaken (by decide) le_rfl

end Rank2.Local.Fuse
