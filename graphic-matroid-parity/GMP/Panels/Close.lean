import GMP.Panels.GroupBan

/-!
# Whole-shell closure

The auxiliary unused slot of an off-center record may be cleared together
with its first slot. Thus the paid closure routine requires only one
offset array, for every record in a shell, and two scans.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n H : ℕ} (q : Directory S)

def close (p : Collection S × ℕ) : Run (Collection S) :=
  Cost.bind (frame (groupBan q) (p.2,p.1,p.2,0)) fun t =>
  groupBan q (t.2,t.1,1)

theorem close_checked : Checked Bit (close q) := by
  certify_cost [Checked.frame (W := ℕ) (groupBan_checked q),groupBan_checked q]

abbrev Owners (n : ℕ) := ℕ → Pair (List (Fin n))

def covers (o : Owners n) (H : ℕ) := (o H).1.toFinset ∪ (o H).2.toFinset
def closeCost (o : Owners n) (H : ℕ) := 15*((o H).1.length+(o H).2.length)+19

structure ListedOwner (r : Groups) (o : Owners n) (H : ℕ) : Prop where
  fst : Interval r H 0 (o H).1
  snd : Interval r H 1 (o H).2

variable {q} {u v : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b c : Book} {r : Groups} {o : Owners n}

theorem ListedOwner.close (list : ListedOwner r o H) (fit : Fits C u s)
    (loc : Located C b) :
    Cleared C u (r,b,s) (covers o H) (Commit.close q ((r,b,s),H)) (closeCost o H) := by
  obtain ⟨l,v,ok,h,cost⟩ := list.fst.groupBan fit loc
  obtain ⟨e,w,good,k,paid⟩ := list.snd.groupBan ok (h.located loc)
  let t := groupBan q ((r,b,s),H,0)
  have eq : t.1 = (r,t.1.2.1,t.1.2.2) := Prod.ext l rfl
  unfold t at eq
  simp only [Commit.close,frame,Cost.bind]
  rw [eq]
  refine ⟨e,w,good,h.chain k,?_⟩
  dsimp only [closeCost] at *
  omega

end GMP.Panels.Commit
