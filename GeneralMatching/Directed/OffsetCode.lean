import GeneralMatching.Directed.Offsets

namespace GM.Directed.PairCode
open WM.Machine WM.Machine.Code
noncomputable section

def zero {A : Type} : Code ℝ (fun _ : A => (0:Weight)) :=
  (atom .zero).pair (atom .zero)
def add : Code ℝ (fun a : Weight × Weight => a.1 + a.2) :=
  (arg.fst.fst.binary arg.snd.fst .plus).pair (arg.fst.snd.binary arg.snd.snd .plus)
def sub : Code ℝ (fun a : Weight × Weight => a.1 - a.2) :=
  (arg.fst.fst.binary arg.snd.fst .minus).pair (arg.fst.snd.binary arg.snd.snd .minus)

theorem zero_time {A : Type} (a : A) : zero.time a ≤ 3 := by unfold zero; scalar_time; omega
theorem add_time (x y : Weight) : add.time (x,y) ≤ 30 := by unfold add; scalar_time; omega
theorem sub_time (x y : Weight) : sub.time (x,y) ≤ 30 := by unfold sub; scalar_time; omega
end
end GM.Directed.PairCode

namespace GM.Offsets.P
open WM WM.Machine WM.Machine.Code WM.BinaryNear
open GM.Directed
noncomputable section

def delta : Code ℝ (fun i : ℕ × Store × ℕ => Offsets.delta i.1 i.2.1 i.2.2) :=
  ((arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)).seq Trie.P.get).binary PairCode.zero .getD

def ascend : Code ℝ (fun i : (ℕ × Store) × Entry => Offsets.ascend i.1.1 i.1.2 i.2) :=
  let j := arg.snd.fst
  let par := ((arg.fst.fst.pair (arg.fst.snd.fst.pair j)).seq DSU.P.cell).fst
  let d := (arg.fst.fst.pair (arg.fst.snd.pair j)).seq delta
  par.pair ((arg.snd.snd.pair d).seq PairCode.add)

def locate : Code ℝ (fun i : ℕ × Store × ℕ => Offsets.locate i.1 i.2.1 i.2.2) :=
  times (A:=Entry) arg.fst (arg.snd.snd.pair PairCode.zero)
    (((arg.fst.fst.pair arg.fst.snd.fst).pair arg.snd).seq ascend)

def attach : Code ℝ (fun i : ℕ × Store × ℕ × ℕ × Weight =>
    Offsets.attach i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) :=
  let a := arg.snd.snd
  ((arg.fst.pair (arg.snd.fst.fst.pair (a.fst.pair a.snd.fst))).seq DSU.P.hook).pair
    ((arg.fst.pair (arg.snd.fst.snd.pair a.snd)).seq Trie.P.store)

abbrev Action := ℕ × Store × Entry × Entry × Weight
def unite : Code ℝ (fun i : Action => Offsets.unite i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) :=
  let u := arg.snd.snd.fst
  let v := arg.snd.snd.snd.fst
  let mu := ((arg.fst.pair (arg.snd.fst.fst.pair u.fst)).seq DSU.P.cell).snd
  let mv := ((arg.fst.pair (arg.snd.fst.fst.pair v.fst)).seq DSU.P.cell).snd
  let w := (((arg.snd.snd.snd.snd.pair u.snd).seq PairCode.sub).pair v.snd).seq PairCode.add
  let neg := (PairCode.zero.pair w).seq PairCode.sub
  branch (u.fst.binary v.fst .eqI) arg.snd.fst (branch (mv.binary mu .leI)
    ((arg.fst.pair (arg.snd.fst.pair (u.fst.pair (v.fst.pair neg)))).seq attach)
    ((arg.fst.pair (arg.snd.fst.pair (v.fst.pair (u.fst.pair w)))).seq attach))

def add : Code ℝ (fun i : ℕ × Store × Arc => Offsets.add i.1 i.2.1 i.2.2) :=
  let u := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.fst)).seq locate
  let v := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.snd.fst)).seq locate
  (arg.fst.pair (arg.snd.fst.pair (u.pair (v.pair arg.snd.snd.snd.snd.snd)))).seq unite

def build : Code ℝ (fun i : ℕ × Arcs => Offsets.build i.1 i.2) :=
  arg.snd.scan ((atom .empty).pair (atom .empty)) ((arg.fst.fst.pair arg.snd).seq add)

def difference : Code ℝ (fun i : ℕ × Store × ℕ × ℕ =>
    Offsets.difference i.1 i.2.1 i.2.2.1 i.2.2.2) :=
  let u := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq locate
  let v := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)).seq locate
  (u.snd.pair v.snd).seq PairCode.sub

theorem delta_time (n : ℕ) (g : Store) (i : ℕ) : delta.time (n,g,i) ≤ 151*n+100 := by
  have := Trie.P.get_time (W:=ℝ) n i g.2
  unfold delta PairCode.zero
  scalar_time; omega

theorem ascend_time (n : ℕ) (g : Store) (e : Entry) : ascend.time ((n,g),e) ≤ 302*n+250 := by
  have := delta_time n g e.1
  have := DSU.P.cell_time n g.1 e.1
  have := PairCode.add_time e.2 (Offsets.delta n g e.1)
  unfold ascend
  scalar_time; omega

theorem locate_time (n : ℕ) (g : Store) (i : ℕ) : locate.time (n,g,i) ≤ (302*n+300)*n+30 := by
  unfold locate
  apply le_trans (times_le _ _ _ _ (302*n+290) ?_)
  · unfold PairCode.zero; scalar_time; simp only [Nat.add_mul]; omega
  · intro e
    have := ascend_time n g e
    scalar_time; omega

theorem attach_time (n : ℕ) (g : Store) (u v : ℕ) (d : Weight) :
    attach.time (n,g,u,v,d) ≤ 1250*(n+1) := by
  have := DSU.P.hook_time n g.1 u v
  have := Trie.P.store_time n g.2 v d
  unfold attach
  scalar_time; omega

theorem unite_time (n : ℕ) (g : Store) (u v : Entry) (d : Weight) :
    unite.time (n,g,u,v,d) ≤ 2000*(n+1) := by
  have := attach_time n g u.1 v.1 (0-(d-u.2+v.2))
  have := attach_time n g v.1 u.1 (d-u.2+v.2)
  have := DSU.P.cell_time n g.1 u.1
  have := DSU.P.cell_time n g.1 v.1
  have := PairCode.sub_time d u.2
  have := PairCode.add_time (d-u.2) v.2
  have := PairCode.sub_time 0 (d-u.2+v.2)
  have := PairCode.zero_time (n,g,u,v,d)
  simp only [unite]
  rw [time_branch]
  split
  · scalar_time; omega
  · rw [time_branch]
    split <;> scalar_time <;> omega

theorem add_time (n : ℕ) (g : Store) (e : Arc) : add.time (n,g,e) ≤ 3000*(n+1)^2 := by
  have := locate_time n g (src e)
  have := locate_time n g (dst e)
  have := unite_time n g (Offsets.locate n g (src e)) (Offsets.locate n g (dst e)) (wt e)
  unfold add
  scalar_time
  simp only [src,dst,wt] at *
  ring_nf at *
  omega

theorem build_time (n : ℕ) (l : Arcs) : build.time (n,l) ≤ 3100*(n+1)^2*l.length+20 := by
  unfold build
  apply le_trans (scan_le _ _ _ _ (3000*(n+1)^2+20) ?_)
  · scalar_time; ring_nf; omega
  · intro e _ g
    have := add_time n g e
    scalar_time; omega

theorem difference_time (n : ℕ) (g : Store) (v q : ℕ) :
    difference.time (n,g,v,q) ≤ 1000*(n+1)^2 := by
  have := locate_time n g v
  have := locate_time n g q
  have := PairCode.sub_time (Offsets.locate n g v).2 (Offsets.locate n g q).2
  unfold difference
  scalar_time
  ring_nf at *
  omega
end
end GM.Offsets.P
