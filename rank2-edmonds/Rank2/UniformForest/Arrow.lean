import Rank2.UniformForest.Winning

/-! Independent records of all the retained routes. The two
endpoints are old roots. Current roots are looked up by two owner
queries. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

open Run

variable {x : A K}



structure Arrow (m p : ℕ) where
  tail : Fin m
  head : Fin m
  pivot : Line m
  arm : Line m
  first : Fin m
  second : Fin m
  full : Option (Fin p)
  part : Option (Fin p)

namespace Arrow

noncomputable def pack (a : Archive O) (i : Archive.Items a) : Arrow m p :=
  let t := a.third i.1 i.2
  ⟨atRoot O i.1,atRoot O i.2.val,O.forest.inPivot i.1,t.arm,
    t.memo.u,t.memo.v,t.memo.full.c,t.memo.part.c⟩

def answer (d : Sheet m) (r : Fin m) (a : Arrow m p) : Ray m p :=
  ⟨a.pivot,a.arm,true,⟨a.first,a.second,Board.port true
    (if zone d r a.second then a.part else a.full)⟩⟩

abbrev Table (m p : ℕ) := Vector (Option (Ray m p)) m

def insert (t : Table m p) (i : Fin m) (x : Ray m p) :=
  t.set i.val (some x) i.isLt

theorem inserted (t : Table m p) (i j : Fin m) (x : Ray m p) :
    (insert t i x).get j = if i = j then some x else t.get j :=
  get_write .. 

def post (d : Sheet m) (a : Arrow m p) (t : Table m p) : Table m p :=
  let i := root d a.tail
  let j := root d a.head
  if i = j then t else insert t i (answer d i a)

def supply (d : Sheet m) : List (Arrow m p) → Run (Table m p)
  | [] => clear m none
  | a::l => pass (supply d l) fun t => .step (post d a t) 144

theorem updated (hd : Describes D Y) (h : Tracks O Y) (i : O.nodes) :
    root D (atRoot O i) = atRoot Y (h.whereAt i) := by
  unfold root
  rw [hd.name (h.whereAt i) (atRoot O i) (h.carry.move i _ (O.forest.tree i).mem)]
  rfl

theorem answer_ok (hd : Describes D Y) (j : Y.nodes)
    (r : book.External H j) :
    answer D (atRoot Y j) (pack book ⟨r.i,r.k⟩) = Archive.ray r := by
  let f := Ref.point (atRoot Y j) j rfl
  have he : ∀ i, zone D (atRoot Y j) i = Y.forest.set j i := by
    intro i
    have hp := f.part hd i
    rw [show f.idx = j from Ref.idx_point ..] at hp
    exact hp
  simp only [answer,pack,Archive.ray,Circuit.Memo.outer,he]

open scoped Classical
open GroupWrite

def Described (H : Tracks O Y) (book : Archive O)
    (f : Y.nodes → Option (Archive.Items book)) (t : Table m p) :=
  ∀ i, t.get (atRoot Y i) = (book.adviceAt H i (f i)).map Archive.ray

theorem posted (hd : Describes D Y) (i : Archive.Items book)
    {f : Y.nodes → Option (Archive.Items book)} {t : Table m p}
    (hf : Described H book f t) :
    Described H book (scatter (book.tail H) (book.escapes H) i f)
      (post D (pack book i) t) := by
  intro j
  unfold post
  rw [show (pack book i).tail = atRoot O i.1 from rfl,
    show (pack book i).head = atRoot O i.2.val from rfl, updated hd H,updated hd H,
    scatter,Archive.escapes,Archive.tail]

  by_cases h : H.whereAt i.2.val = H.whereAt i.1
  · rw [ite_eq_left (congrArg (atRoot Y) h.symm), ite_eq_right (not_not_intro h)]
    exact hf j
  · have he : atRoot Y (H.whereAt i.1) ≠ atRoot Y (H.whereAt i.2.val) :=
      fun e => h ((distinct_roots Y) e).symm
    rw [ite_eq_right he,ite_eq_left h,inserted]
    by_cases hj : H.whereAt i.1 = j
    · subst j
      rw [ite_eq_left rfl,Function.update_self,Archive.adviceAt,dite_eq_left ⟨rfl,h⟩,
        Option.map_some]
      exact congrArg some (answer_ok hd _ (book:=book) (H:=H) ⟨i.1,i.2,rfl,h⟩)
    · rw [ite_eq_right (fun e => hj (distinct_roots Y e)),Function.update_of_ne (Ne.symm hj)]
      exact hf _

theorem supplied (hd : Describes D Y) (H : Tracks O Y) (book : Archive O)
    (l : List (Archive.Items book)) :
    Post (supply D (l.map (pack book))) (6*m+6+l.length*148) 0
      (Described H book (winners (book.tail H) (book.escapes H) l)) := by
  induction l with
  | nil =>
    refine ⟨fun j => get_clear none _,le_rfl,le_rfl⟩
  | cons i l ih =>
    exact (ih.pass (w':=144) (b':=0) (f:=fun t => .step (post D (pack book i) t) 144)
      (fun _ ht => ⟨posted hd i ht,le_rfl,le_rfl⟩)).mono
        (by simp only [List.length_cons,Nat.succ_mul];omega) le_rfl

end Arrow
end Queue
end Rank2.UniformForest
