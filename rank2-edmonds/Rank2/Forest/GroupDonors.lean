import Rank2.Forest.GroupTallies

/-! The majority donor directory. A component can inherit at most one
majority child. If no item survives the scatter its source is empty. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Donation

variable {m p : ℕ} {Y Z : Memory m p} {K : Type} {A : Wire}

def eligible (f : Y.nodes → Z.nodes) (i : Y.nodes) :=
  count (Z.forest.set (f i)) < 2*count (Y.forest.set i)

structure Selection (f : Y.nodes → Z.nodes) where
  chosen : Z.nodes → Option Y.nodes
  localTo : ∀ (j : Z.nodes) (i : Y.nodes), chosen j = some i → f i = j

variable {f : Y.nodes → Z.nodes} {j : Z.nodes} {i : Y.nodes}

theorem recorded (h : donor f j = some i) : f i = j := by
  unfold donor at h
  split at h
  · next he =>
    exact Option.some.inj h ▸ he.choose_spec.1
  contradiction

def expected (f : Y.nodes → Z.nodes) : Selection f :=
  ⟨donor f,fun _ _ h => recorded h⟩

theorem Selection.inside (t : Selection f) (hc : Charge.Carries Y.forest Z.forest f)
    (j : Z.nodes) : Inside (Y.portion (t.chosen j)) (Z.forest.set j) := by
  cases he : t.chosen j with
  | none => exact fun _ h => nomatch h
  | some i =>
    have h := hc.move i
    rw [t.localTo j i he] at h
    exact h

def authorize (f : Y.nodes → Z.nodes) (j : Z.nodes) : Option Y.nodes → Option Y.nodes
  | none => none
  | some i => if f i = j then some i else none

def package (f : Y.nodes → Z.nodes) (d : Z.nodes → Option Y.nodes) : Selection f where
  chosen j := authorize f j (d j)
  localTo j i he := by
    cases h : d j with
    | none => simp [h,authorize] at he
    | some u =>
      rw [h,authorize] at he
      split at he
      · next hu => exact Option.some.inj he ▸ hu
      contradiction

theorem packaged (hc : Charge.Carries Y.forest Z.forest f)
    {d : Z.nodes → Option Y.nodes}
    (hd : ∀ j, GroupWrite.Found f (eligible f) j (d j)) : package f d = expected f := by
  have ext {s t : Selection f} (he : s.chosen = t.chosen) : s = t := by
    cases s; cases t
    simp only [Selection.mk.injEq]
    exact he
  apply ext
  funext j
  change authorize f j (d j) = donor f j
  have hh := hd j
  cases h : d j with
  | none =>
    rw [h,GroupWrite.Found] at hh
    have hn : ¬ ∃ i, majority f j i := by
      rintro ⟨i,he,hs⟩
      exact hh i he (by unfold eligible; rwa [he])
    rw [donor,dite_eq_right hn]
    rfl
  | some i =>
    rw [h,GroupWrite.Found] at hh
    obtain ⟨he,hi⟩ := hh
    unfold eligible at hi
    rw [he] at hi
    rw [authorize,ite_eq_left he,hc.donor_eq ⟨he,hi⟩]

abbrev Sizes (Y Z : Memory m p) :=
  Both (GroupWrite.Directory Y.nodes) (GroupWrite.Directory Z.nodes)

def test (f : Y.nodes → Z.nodes) (i : Y.nodes) :
    Code (Both A (Sizes Y Z)) Flag :=
  let k : Code (Both A (Sizes Y Z)) Index := Code.atIdx (.seq .snd .fst) i
  let n : Code (Both A (Sizes Y Z)) Index := Code.atIdx (.seq .snd .snd) (f i)
  .le (.plus n (.number 1)) (.plus k k)

def seek (f : Y.nodes → Z.nodes) : Select A (Selection f) :=
  .keep (.pair (GroupWrite.sizes Y) (GroupWrite.sizes Z))
    ((GroupWrite.select m (fun i => .addr (f i)) (test f)).bind fun d =>
      .send (package f d) .fst)

end Donation
end Rank2.Forest
