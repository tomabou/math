import Rank2.Internal.Plan

/-! The protected quadruples are addressed directly from the cycle
certificate and the fixed number of linear schedules. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Plan
open Cut

variable {m n w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A : Wire} {X : A K} {W Z : Cells m K} {R : Reader A m}
    {i j t p q k l : Fin m} {u : Bool} {S V : Set (Fin m)} {T : Ticket m}
    {f : Parents m} {P : Code A (WireP m)} {counts : Count}

def cover (P : Code A (WireP m)) (x : Fin m) : SiteAddr A m :=
  .cond ((P.seq .fst).atIdx x) (.addr x) (name P 0)

def fourAt (P : Code A (WireP m)) : Labels m → Fin 4 → SiteAddr A m
  | .inl (a,b,c,d) => ![name P a,name P b,name P c,name P d]
  | .inr (.inl (d,l)) =>
    let a := (parent P d).atIdx l
    let b := (child P d).atIdx l
    if d.2 then ![name P d.1,b,a,b] else ![name P d.1,a,b,a]
  | .inr (.inr (.inl (u,l))) =>
    let a := (prev P u).atIdx l
    let b := (child P (index u,true)).atIdx l
    ![a,b,a,b]
  | .inr (.inr (.inr x)) => fun _ => cover P x

def look (P : Code A (WireP m)) (d : Query m) : Fin 4 → SiteAddr A m :=
  let s := fourAt P d.2
  if d.1 then s else ![s 1,s 0,s 3,s 2]

def fiveAt (P : Code A (WireP m)) (r : SiteAddr A m) (d : Query m) : Fin 5 → SiteAddr A m :=
  let s := look P d
  ![r,s 0,s 1,s 2,s 3]

def five (T : Ticket m) (f : Parents m) (k x : Fin m) (d : Query m) : Fin 5 → Fin m :=
  let s := query k T f d
  places x (s 0) (s 1) (s 2) (s 3)

theorem addr4 {a b c d : SiteAddr A m} (ha : At g a X i) (hb : At g b X j)
    (hc : At g c X p) (hd : At g d X q) :
    Addresses g ![a,b,c,d] X ![i,j,p,q] := by
  intro l
  fin_cases l
  · exact ha
  · exact hb
  · exact hc
  · exact hd

variable (hp : Peek g P X (pack k T f))
include hp

theorem cover_ok (x : Fin m) : At g (cover P x) X (boundary T.sites k x) := by
  have ht := at_mask (hp.left.cost (low_mask g (leaves k))) x
  apply (ht.choose (p := .addr x) (q := name P 0)
    (v := boundary T.sites k x) (w' := 2) (h' := 0) ?_ ?_).weaken (by decide) le_rfl
  · intro he
    rw [boundary,ite_eq_right he]
    exact (Cost.addr ..).weaken (by decide) le_rfl
  · intro he
    rw [boundary,ite_eq_left (not_not.mp he)]
    exact name_ok hp _

theorem fourAt_ok (d : Labels m) :
    Addresses g (fourAt P d) X (slot k T f d) := by
  rcases d with ⟨a,b,c,d⟩|⟨d,l⟩|⟨u,l⟩|x
  · exact addr4 (at_name hp a) (at_name hp b) (at_name hp c) (at_name hp d)
  · have ha : At g ((parent P d).atIdx l) X (T.a d l) :=
      ((parent_ok hp _).get _).weaken (by decide) le_rfl
    have hb := at_child hp d l
    simp only [fourAt,slot]
    split
    · exact addr4 (at_name hp d.1) hb ha hb
    · exact addr4 (at_name hp d.1) ha hb ha
  · have ha : At g ((prev P u).atIdx l) X (f u l) :=
      ((prev_ok hp _).get _).weaken (by decide) le_rfl
    have hb := at_child hp (index u,true) l
    exact addr4 ha hb ha hb
  · exact fun _ => cover_ok hp x

theorem look_ok (d : Query m) :
    Addresses g (look P d) X (query k T f d) := by
  have h := fourAt_ok hp d.2
  simp only [look,query]
  split
  · exact h
  · exact addr4 (h 1) (h 0) (h 3) (h 2)

theorem fiveAt_ok {r : SiteAddr A m} (hr : At g r X i) (d : Query m) :
    Addresses g (fiveAt P r d) X (five T f k i d) := by
  have h := look_ok hp d
  intro l
  fin_cases l
  · exact hr
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3

end Rank2.Internal.Star.Plan
