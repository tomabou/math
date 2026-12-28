import GMP.Time.Search.JoinImage
import GMP.Time.Search.Stop
import GMP.Outer.Laws
import GMP.Shell.Decode

/-!
# From ordered search results to Boolean mask packets

A miss retains the old board. A hit reads two gate identifiers and
decodes one XOR seed through the same checked backward tape sweep
as the final terminal choices of a table call. The extra work has a
uniform linear bound. The probe call needs only the flag.
-/

namespace GMP.Search.Calls

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI Ordered Ordered.Input Names Routes
open GMP.Outer

abbrev Reply := Board × Paths × HitMark ℕ

def prepare (z : Reply) : Run (GMP.Input × Tape.In) :=
  Cost.bind (Cost.read z.2.1.2 z.2.2.2.2.1 0) fun i =>
  Cost.bind (Cost.read z.2.1.2 z.2.2.2.2.2 0) fun j =>
  Cost.bind (Cost.extend ((z,i),j) 1 (i,j)) fun u =>
  ret (u.1.1.1.1.1,((u.1.1.1.2.1.1.gates,u.2),u.1.1.1.1.2))

theorem prepare_checked : Checked Bit prepare := by certify_cost

theorem prepare_val (board : Board) (p : Paths) (b : Bool) (k i j : ℕ) :
    prepare (board,p,b,k,i,j) =
      ((board.1,(p.1.gates,#[(Paths.ref p.2 i,Paths.ref p.2 j)]),board.2),9) := rfl

def finish (z : Reply) : Run Packet :=
  branch (ret z.2.2.1)
    (fun _ =>
      Cost.bind (prepare z) fun a =>
      Cost.bind (Cost.frame Tape.decode a) fun b => ret (b,false))
    (fun _ => ret (z.1,true))

theorem finish_checked : Checked Bit finish := by
  certify_cost [prepare_checked,Tape.checkedDecode (F := Bit)]

theorem finish_miss (b : Board) (p : Paths) (k i j : ℕ) :
    finish (b,p,false,k,i,j) = ((b,true),1) := rfl

theorem finish_hit (b : Board) (p : Paths) (k i j : ℕ) :
    let y := Tape.decode ((p.1.gates,#[(Paths.ref p.2 i,Paths.ref p.2 j)]),b.2)
    finish (b,p,true,k,i,j) = (((b.1,y.1),false),0+(9+(y.2+0+1)+1)+1) := by
  simp only [finish,branch,ret,ite_true,Cost.bind,Cost.frame,prepare_val]

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {z : Reply} {p : Paths} {t : State (Node n m) Bit} {x y : Node n m}
    {mark : HitMark ℕ} {j : ℕ}

/-- Numeric names at an accepted hit are exactly the two represented
search names. The same image covers either stopping case. -/
def Reports (p : Paths) (tag : HitMark ℕ) (r : Result (State (Node n m) Bit) (Node n m)) :=
  (∃ V, Image p r.state V) ∧
    match r with
    | .done _ => tag.1 = false
    | .hit _ j x y => tag = (true,j,num x,num y)

structure Agrees (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ) (z : Reply) :
    Prop where
  hold : z.1 = board G s
  report : Reports z.2.1 z.2.2 (Reverse.execute G.matrix s (2*m+n) k).1

theorem Agrees.probe (h : Agrees G s k z) :
    z.2.2.1 = (runUntil G.matrix s k).isSome := by
  have flag := h.report.2
  unfold runUntil
  cases eq : (Reverse.execute G.matrix s (2*m+n) k).1 with
  | done => rw [eq] at flag; exact flag
  | hit => rw [eq] at flag; rw [flag]; rfl

theorem hit_spec (hs : Independent G.matrix s)
    (out : Reports p mark (.hit t j x y))
    (hit : (Reverse.execute G.matrix s (2*m+n) k).1 = .hit t j x y) :
    let a := finish (board G s,p,mark)
    a.1 = (board G (Reverse.project s t x y),false) ∧
      a.2 ≤ 47 + 14*m + 32*Tree.capacity n m := by
  obtain ⟨⟨V,img⟩,eq⟩ := out
  change Image p t V at img
  obtain ⟨_,lx,ly,_⟩ := Reverse.hit_data hs (Nat.le_add_right _ _) hit
  obtain ⟨valid,ready,e⟩ := img.hit hs hit lx ly
  obtain ⟨val,cost⟩ := Tape.decode_spec valid ready s
  rw [e] at val
  rw [eq,finish_hit]
  change _ ≤ 20 + 14*m + 32*p.1.gates.size + 15*1 at cost
  rw [(Paths.Data.capacity img)] at cost
  simp only [board,val,true_and]
  omega

theorem Agrees.finish (h : Agrees G s k z) (hs : Independent G.matrix s) :
    (Calls.finish z).1 = response G s (runUntil G.matrix s k) ∧
      (Calls.finish z).2 ≤ 47 + 14*m + 32*Tree.capacity n m := by
  obtain ⟨hold,report⟩ := h
  rcases z with ⟨b,p,u,i,a,c⟩
  change b = _ at hold
  subst b
  unfold runUntil
  cases eq : (Reverse.execute G.matrix s (2*m+n) k).1 with
  | done t =>
    rw [eq] at report
    have none : u = false := report.2
    rw [none,finish_miss]
    exact ⟨rfl,by omega⟩
  | hit t j x y =>
    rw [eq] at report
    exact hit_spec hs report eq

theorem Agrees.span (h : Agrees G s (n/2) z) (hs : Independent G.matrix s) :
    elapsed (n/2) z.2.2 ≤ spanLength n s (GMP.Search.next G.matrix s) := by
  have tag := h.report.2
  unfold GMP.Search.next runUntil
  cases eq : (Reverse.execute G.matrix s (2*m+n) (n/2)).1 with
  | done t =>
    rw [eq] at tag
    have miss : z.2.2.1 = false := tag
    simp [elapsed,miss,spanLength]
    omega
  | hit t j x y =>
    rw [eq] at tag
    have hit : z.2.2 = (true,j,num x,num y) := tag
    have d : distance s (Reverse.project s t x y) = 2*j+1 :=
      (Reverse.hit_shape hs (Nat.le_add_right _ _) eq).2
    simp [elapsed,hit,spanLength,d]
    omega

theorem Agrees.elapsed_le (h : Agrees G s k z) (hs : Independent G.matrix s) :
    elapsed k z.2.2 ≤ k := by
  have tag := h.report.2
  cases eq : (Reverse.execute G.matrix s (2*m+n) k).1 with
  | done t =>
    rw [eq] at tag
    have miss : z.2.2.1 = false := tag
    simp [elapsed,miss]
  | hit t j x y =>
    rw [eq] at tag
    have hit : z.2.2 = (true,j,num x,num y) := tag
    simpa [elapsed,hit] using (Reverse.hit_ready hs (Nat.le_add_right _ _) eq).1

end GMP.Search.Calls

