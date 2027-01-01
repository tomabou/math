import GeneralMatching.PackCode

namespace GM.Double
open WM (src dst number wt total)
open WM.Mirror (Index Map Originals originals project)
open WM.Machine WM.Machine.Code
open WM.Machine.Cmd (onInput)
noncomputable section

abbrev Scratch := Map × Originals ℝ × Originals ℝ × Parallel.Bucket

def prepare (x : Objective × Edges) (s : Scratch) : Input × Scratch :=
  let p := build x s.1
  let r := WM.Parallel.collapse ((p.1.1,p.1.1),p.1.2.map orderEdge) s.2.2.2
  ((p.1.1,r.1),p.2,originals x.2 s.2.1,originals p.1.2 s.2.2.1,r.2)

def recover (M : Edges) (s : Scratch) : Edges × Scratch :=
  (project 0 s.2.1 (restore s.2.2.1 M),s)

def coreGraph (G : Graph) (c : Objective) (s : Scratch) :=
  target c (ranked G s.1) s.2.2.2

theorem recover_best {G : Graph} {c : Objective} {s : Scratch} {M : Edges}
    (hm : Cheapest (coreGraph G c s) M) :
    Best G.edges (score c) (recover M (prepare (c,G.edges) s).2).1 :=
  target_best (ranked G s.1)
    (WM.Mirror.stored (graph c (ranked G s.1)).split s.2.2.1)
    (WM.Mirror.stored G.split s.2.1) hm

namespace P

def order : Code ℝ (fun i : Input => ((i.1,i.1),i.2.map orderEdge)) :=
  (arg.fst.pair arg.fst).pair
    (arg.snd.map (branch (arg.snd.snd.fst.binary arg.snd.snd.snd.fst .leI) arg.snd
      (arg.snd.fst.pair (arg.snd.snd.snd.fst.pair
        (arg.snd.snd.fst.pair arg.snd.snd.snd.snd)))))

theorem order_time (i : Input) : order.time i ≤ 110*i.2.length+20 := by
  unfold order
  rw [time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (map_le _ _ _ 67 ?_) _) _)
  · scalar_time; omega
  · intros; scalar_time; split <;> omega

def prepare : Cmd ℝ Double.prepare :=
  (onInput arg.snd WM.Mirror.P.originals.left.right).before <|
    build.left.seq <|
    (onInput arg.snd WM.Mirror.P.originals.left.right.right).before <|
    (onInput order WM.Parallel.P.collapse.right.right.right).bind <|
      .pure (arg.fst.fst.pair arg.snd)

theorem prepare_time (G : Graph) (c : Objective) (s : Scratch) :
    prepare.time (c,G.edges) s ≤ 4200*G.m+550 := by
  let H := graph c (ranked G s.1)
  have hl : H.m ≤ 4*G.m := (sizes c (ranked G s.1)).2
  have ho := WM.Mirror.P.originals_time G.edges s.2.1
  have hb := build_time G c s.1
  have ha := WM.Mirror.P.originals_time H.edges s.2.2.1
  have hp := order_time H.input
  have ht := WM.Parallel.P.collapse_time ((H.n,H.n),H.edges.map orderEdge) s.2.2.2
  simp only [Graph.input,List.length_map] at hp ht
  unfold prepare
  mirror_time
  simp only [Graph.m,H,graph,Double.build] at *
  omega

def restore : Cmd ℝ (reading (fun (M : Edges) s => GM.restore s M)) :=
  Cmd.readMap (b:=fun (x : Edges × Edge) (s : Originals ℝ) => s (number x.2)) arg
    (onInput (f:=fun x : Edges × Edge => number x.2) arg.snd.fst Cmd.read)

theorem restore_time (M : Edges) (s : Originals ℝ) :
    restore.time M s ≤ 85*M.length+14 := by
  unfold restore
  apply le_trans (Cmd.readMap_le _ _ _ _ 20 ?_)
  · scalar_time; omega
  · intros; mirror_time; omega

def recover : Cmd ℝ Double.recover :=
  restore.left.right.right.seq WM.Mirror.P.project.left.right

theorem recover_time (M : Edges) (s : Scratch) :
    recover.time M s ≤ 305*M.length+65 := by
  have hr := restore_time M s.2.2.1
  have hp := WM.Mirror.P.project_time (GM.restore s.2.2.1 M) s.2.1
  rw [show (GM.restore s.2.2.1 M).length = M.length from List.length_map _] at hp
  unfold recover
  mirror_time
  omega

end P
end
end GM.Double
