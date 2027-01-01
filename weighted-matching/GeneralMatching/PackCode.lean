import GeneralMatching.Normalize

/-!
# §1　前処理のプログラム

整列に代え、参照ライブラリの assign と collapse を用いる。
いずれも触れるセルだけを明示的に初期化するので、全配列の
一括初期化も、孤立点数に比例する費用も必要としない。
-/
namespace GM.Double
open WM (src dst number wt total)
open WM.Mirror (Index Map rank assign Originals originals project)
open WM.Machine WM.Machine.Code
open WM.Machine.Cmd (onInput)
noncomputable section

def build (i : Objective × Edges) (s : Map) : Input × Map :=
  let a := layout i.2 s
  ((2*a.1,pack i.1 a i.2),a.2)

namespace P

def ends : Code ℝ GM.ends :=
  (arg.map arg.snd.snd.fst).append (arg.map arg.snd.snd.snd.fst)

theorem ends_time (E : Edges) : ends.time E ≤ 160*E.length+45 := by
  unfold ends
  apply le_trans (append_le _ _ _)
  have hl := map_le (W:=ℝ) (arg (Γ:=Edges)) (b:=fun i : Edges × Edge => src i.2)
    arg.snd.snd.fst E 10 (by intros; scalar_time; omega)
  have hr := map_le (W:=ℝ) (arg (Γ:=Edges)) (b:=fun i : Edges × Edge => dst i.2)
    arg.snd.snd.snd.fst E 12 (by intros; scalar_time; omega)
  simp only [List.length_map,Code.arg,time_atom,WM.Machine.Op.steps,src,dst] at hl hr ⊢
  omega

def clean : Code ℝ GM.clean :=
  arg.filter ((arg.snd.snd.fst.binary arg.snd.snd.snd.fst .eqI).unary .negB) |>.castFun
    (by intro l; simp [GM.clean,src,dst])

theorem clean_time (E : Edges) : clean.time E ≤ 80*E.length+10 := by
  rw [clean,time_castFun]
  apply le_trans (filter_le _ _ _ 30 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

abbrev Pack := ℕ × Edges × Edges

def links : Code ℝ (fun i : ℕ => (List.range i).map link) :=
  (arg.seq range).map
    ((((nat 4).binary arg.snd .mulI).binary (nat 2) .plusI).pair
      (((nat 2).binary arg.snd .mulI).pair
        ((((nat 2).binary arg.snd .mulI).binary (atom .oneI) .plusI).pair (atom .zero))))

theorem links_time (n : ℕ) : links.time n ≤ 200*n+25 := by
  unfold links
  apply le_trans (map_le _ _ _ 115 ?_)
  · have := range_time (W:=ℝ) n
    rw [List.length_range]; mirror_time; omega
  · intros; mirror_time; omega

def join : Code ℝ (fun i : Pack =>
    (2*i.1, i.2.1 ++ i.2.2 ++ (List.range i.1).map link)) :=
  ((nat 2).binary arg.fst .mulI).pair
    ((arg.snd.fst.append arg.snd.snd).append (arg.fst.seq links))

theorem join_time (x : Pack) : join.time x ≤
    76*x.2.1.length + 38*x.2.2.length + 200*x.1 + 80 := by
  unfold join
  rw [time_pair]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_left (append_le _ _ _) _) _)
  have h := append_le (arg.snd.fst (Γ := Pack) (W := ℝ)) arg.snd.snd x
  have j := links_time x.1
  simp only [arg,fst,snd,time_seq,time_atom,WM.Machine.Op.steps,binary,time_pair,nat_time,
    List.length_append] at h ⊢
  omega

abbrev Row := Objective × Edges × ℕ

def offset (k : ℕ) : Code ℝ (fun x : ℕ => 2*x+k) :=
  ((nat 2).binary arg .mulI).binary (nat k) .plusI

def copy (k : ℕ) : Cmd ℝ (reading fun (x : Row × Edge) s =>
    Double.copy x.1.1 (x.1.2.2,s) k x.2) :=
  (onInput arg.snd.snd.fst WM.Mirror.P.rank).bind <|
  (onInput arg.fst.snd.snd.snd.fst WM.Mirror.P.rank).bind <|
    .pure ((((nat 4).binary arg.fst.fst.snd.fst .mulI).binary (nat k) .plusI).pair
      ((arg.fst.snd.seq (offset k)).pair ((arg.snd.seq (offset k)).pair
        ((atom .zero).binary
          ((arg.fst.fst.fst.fst.pair arg.fst.fst.snd).seq WM.Program.scoreCode) .minus))))

theorem copy_time (x : Row × Edge) (s : Map) (k : ℕ) (hk : k ≤ 1) :
    (copy k).time x s ≤ 255 := by
  unfold copy offset WM.Mirror.P.rank WM.Program.scoreCode
  mirror_time
  split <;> omega

def copies (k : ℕ) : Cmd ℝ (reading fun (x : Row) s =>
    (GM.clean x.2.1).map (Double.copy x.1 (x.2.2,s) k)) :=
  Cmd.readMap (arg.snd.fst.seq clean) (copy k)

theorem copies_time (x : Row) (s : Map) (k : ℕ) (hk : k ≤ 1) :
    (copies k).time x s ≤ 400*x.2.1.length+35 := by
  unfold copies
  apply le_trans (Cmd.readMap_le _ _ _ _ 255 (fun _ _ _ => copy_time _ _ _ hk))
  have hc := clean_time x.2.1
  have hl : (GM.clean x.2.1).length ≤ x.2.1.length := List.length_filter_le _ _
  mirror_time; omega

def send : Cmd ℝ (reading fun (x : Row) s => (2*x.2.2,pack x.1 (x.2.2,s) x.2.1)) :=
  (copies 0).bind <| (onInput arg.fst (copies 1)).bind <|
    .pure ((arg.fst.fst.snd.snd.pair (arg.fst.snd.pair arg.snd)).seq join)

theorem send_time (x : Row) (s : Map) :
    send.time x s ≤ 914*x.2.1.length+200*x.2.2+210 := by
  have h := copies_time x s 0 (by decide)
  have g := copies_time x s 1 (by decide)
  have hb := join_time (x.2.2,(GM.clean x.2.1).map (Double.copy x.1 (x.2.2,s) 0),
    (GM.clean x.2.1).map (Double.copy x.1 (x.2.2,s) 1))
  have hl : (GM.clean x.2.1).length ≤ x.2.1.length := List.length_filter_le _ _
  simp only [List.length_map] at hb
  unfold send
  mirror_time; omega

def build : Cmd ℝ Double.build :=
  (onInput (arg.snd.seq ends) WM.Mirror.P.assign).bind <|
    onInput (arg.fst.fst.pair (arg.fst.snd.pair arg.snd)) send

theorem build_time (G : Graph) (c : Objective) (s : Map) :
    build.time (c,G.edges) s ≤ 1800*G.m+350 := by
  have ht := ends_time G.edges
  have ha := WM.Mirror.P.assign_time (W:=ℝ) (GM.ends G.edges) s
  rw [ends_length] at ha
  have hs := send_time (c,G.edges,(layout G.edges s).1) (layout G.edges s).2
  have hl := (ranked G s).count.1
  unfold build
  mirror_time
  simp only [Graph.m,Double.layout] at *
  omega

end P
end
end GM.Double
