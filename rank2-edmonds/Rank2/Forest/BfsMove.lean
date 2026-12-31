import Rank2.Forest.BfsBoard

/-! One constant-cost operation on the queue and vertex labels.
The two tie checks use ordinary register comparisons. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Device
open Code Run

def labels (m : ℕ) : Code (Board m) (Labels m) := .fst
def queue (m : ℕ) : Code (Board m) (Queue m) := .seq .snd .fst
def front (m : ℕ) : Code (Board m) Index := .seq (.seq .snd .snd) .fst
def back (m : ℕ) : Code (Board m) Index := .seq (.seq (.seq .snd .snd) .snd) .fst
def next (m : ℕ) : Code (Board m) Index := .seq (.seq (.seq .snd .snd) .snd) .snd
def pop (m : ℕ) : Code (Board m) (Board m) :=
  .pair (labels m) (.pair (queue m)
    (.pair (.plus (front m) (.number 1)) (.pair (back m) (next m))))

variable [NeZero m]

def top (m : ℕ) [NeZero m] : Code (Board m) (Site m) :=
  .read (queue m) (.bounded (front m) 0)

def startRoot (m : ℕ) [NeZero m] : Code (Board m) (Board m) :=
  let v : Code (Board m) (Site m) := .bounded (next m) 0
  let inc := Code.plus (next m) (.number 1)
  .cond (.le inc (.number m))
    (.cond ((Code.read (labels m) v).seq .fst)
      (.pair (labels m) (.pair (queue m) (.pair (front m) (.pair (back m) inc))))
      (.pair (.write (labels m) v (.pair (.flag true) (.pair v (.pair v (.number 0)))))
        (.pair (.write (queue m) (.bounded (back m) 0) v)
          (.pair (front m) (.pair (.plus (back m) (.number 1)) inc)))))
    .arg

abbrev Seen (m : ℕ) := Both (Board m) (Site m)

def cross (m : ℕ) [NeZero m] : Code (Seen m) (Board m) :=
  let v : Code (Seen m) (Site m) := .snd
  let u : Code (Seen m) (Site m) := .seq .fst (top m)
  let a : Code (Seen m) (Labels m) := .seq .fst (labels m)
  let q : Code (Seen m) (Queue m) := .seq .fst (queue m)
  let i : Code (Seen m) Index := .seq .fst (front m)
  let j : Code (Seen m) Index := .seq .fst (back m)
  let r : Code (Seen m) Index := .seq .fst (next m)
  let d := (((a.read u).seq .snd).seq .snd).seq .snd
  let newDepth := d.plus (.number 1)
  let f := a.read v
  let prev := ((f.seq .snd).seq .snd).seq .fst
  let dep := ((f.seq .snd).seq .snd).seq .snd
  let root := (f.seq .snd).seq .fst
  let src := ((a.read u).seq .snd).seq .fst
  .cond (f.seq .fst)
    (.cond (.le newDepth dep)
      (.cond (.le (.toNat u) (.toNat prev))
        (.pair (.write a v (.pair (f.seq .fst) (.pair root (.pair u dep))))
          (.pair q (.pair i (.pair j r)))) .fst) .fst)
    (.pair (.write a v (.pair (.flag true) (.pair src (.pair u newDepth))))
      (.pair (.write q (.bounded j 0) v) (.pair i (.pair (.plus j (.number 1)) r))))

variable {K : Type} [Field K] [DecidableEq K] (g : K → ℕ) (s : Scan m) (v : Fin m)

omit [NeZero m] in
theorem pop_ok : Meets ((pop m).run g (board s)) (board s.retire) 2 0 :=
  ⟨rfl,le_rfl,le_rfl⟩

theorem top_ok : Meets ((top m).run g (board s)) s.top 3 0 :=
  ⟨rfl,le_rfl,le_rfl⟩

theorem startRoot_ok :
    Meets ((startRoot m).run g (board s)) (board s.scanRoot) 32 0 := by
  by_cases hl : s.next+1 ≤ m
  · cases he : (s.label (Scan.slot s.next)).seen <;>
      simp [startRoot,labels,queue,front,back,next,board,card,Scan.scanRoot,hl,he,
        Scan.advance,Scan.seed,Scan.add,Code.run,Run.Meets,Run.bind,Run.pure,Run.step,
        Scan.slot] at *
    exact (update_card s.label (Scan.slot s.next) ⟨true,Scan.slot s.next,Scan.slot s.next,0⟩).symm
  · simp [startRoot,labels,queue,front,back,next,board,card,Scan.scanRoot,hl,
      Code.run,Run.Meets,Run.bind,Run.pure,Run.step]

theorem cross_ok :
    Meets ((cross m).run g (board s,v)) (board (s.visit v)) 32 0 := by
  cases he : (s.label v).seen
  · simp [cross,labels,queue,front,back,next,top,board,card,Scan.visit,he,Scan.discover,Scan.add,
      Code.run,Run.Meets,Run.bind,Run.pure,Run.step,Scan.top,Scan.get,Scan.slot]
    exact (update_card s.label v ⟨true,(s.label s.top).root,s.top,(s.label s.top).depth+1⟩).symm
  · by_cases hd : (s.label s.top).depth+1 ≤ (s.label v).depth <;>
      by_cases hp : s.top ≤ (s.label v).parent <;>
      simp only [Scan.top,Scan.get,Scan.slot] at hd hp <;>
      simp [cross,labels,queue,front,back,next,top,board,card,Scan.visit,he,Scan.change,
        Code.run,Run.Meets,Run.bind,Run.pure,Run.step,Scan.top,Scan.get,Scan.slot,hd,hp,
        -Order.add_one_le_iff]
    exact (update_card s.label v ⟨true,(s.label v).root,s.top,(s.label v).depth⟩).symm

end Device

end Rank2.Forest.Bfs
