import GMP.Panels.Respond

/-!
# One simultaneous family survey and disposal

Both samples are read before deleting either class. Otherwise a
split family might appear uniform after the first deletion.
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Dispatch Stack

variable {S : Type} {n d : ℕ} (q : Directory S)

abbrev Ticket (S : Type) := Book × Desk S

def notice (z : Ticket S × ℕ × Pair ℕ) : Run (Ticket S) :=
  Cost.bind (frame survey ((z.1.2.1,z.2.1,z.2.2.2),(z.1.1,z.1.2.2),z.2.2.1)) fun f =>
  Cost.bind (frame survey ((f.1.1,f.1.2.1,f.2.2),f.2.1,f.1.2.2)) fun g =>
  frame (reply q) (g.2.1.1,(g.1.1,g.2.1.2),g.1.2.1,g.1.2.2,g.2.2)

theorem notice_checked : Checked Bit (notice q) := by
  certify_cost [Checked.frame (W := S × ℕ × ℕ) survey_checked,
    Checked.frame (W := S × ℕ × Sample) survey_checked,
    Checked.frame (W := Book) (reply_checked q)]

variable {q} {u : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b : Book} {x y : Fin n} {E F : Option (Fin n)} {xs ys : List (Fin n)}

def noticeCost (b : Book) (p : Pair (Fin n)) := fee b p.1 + fee b p.2 + 17

structure Voter (u : Front (Fin n)) (L : Fin n → ℕ) (d : ℕ)
    (b : Book) (x : Fin n) (xs : List (Fin n)) (E : Option (Fin n)) : Prop where
  listed : ¬ b.simple x.val → b.Lists x xs
  current : ∀ a ∈ family b x xs, L a = d
  pending : ∃ a ∈ family b x xs, u.keep a = true
  impact : Board.Mark u (family b x xs) E

theorem Voter.vote (tag : Voter u C.level d b x xs E) (valid : Fits C u s) :
    let t := survey ((b,s.2),x.val)
    t.1.1 = (b,s.2) ∧ Sign u C.level d E t.1.2 ∧ t.2 ≤ fee b x := by
  obtain ⟨same,poll,pay⟩ := survey_spec valid.roster tag.listed
  exact ⟨same,poll.sign tag.pending tag.impact tag.current,pay⟩

theorem Voter.notice (left : Voter u C.level d b x xs E)
    (right : Voter u C.level d b y ys F)
    (sep : ∀ D, E = some D → F ≠ some D) (valid : Fits C u s) :
    let z := Commit.notice q ((b,s),d,x.val,y.val)
    z.1.1 = b ∧ ∃ v, Fits C v z.1.2 ∧ BothRemoved u v E F ∧
      z.2 + fund C v z.1.2 ≤ fund C u s + noticeCost b (x,y) := by
  obtain ⟨l,act,pay⟩ := left.vote valid
  obtain ⟨r,act',pay'⟩ := right.vote valid
  obtain ⟨v,ok,same,cost⟩ := act.reply act' valid sep
  simp only [Commit.notice,Cost.bind,frame,l,r,Prod.mk.eta,true_and]
  refine ⟨v,ok,same,?_⟩
  unfold noticeCost
  dsimp only
  omega

end GMP.Panels.Commit
