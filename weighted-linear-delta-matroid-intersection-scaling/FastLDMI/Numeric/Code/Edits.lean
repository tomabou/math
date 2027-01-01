import FastLDMI.Numeric.Code.Arrays

/-!
# Updating the compressed tree

Contraction reads only the row of the contracted edge. Remaining side
rows are shared. All endpoint, color and terminal arrays are explicitly
tabulated. A temporary mask is bound before searching it so a repeated
read cannot trigger recomputation of that mask.
-/

namespace FastLDMI.Numeric.Machine.Prog

open Finset

variable {A : Type} {t m : ℕ} {B : A → HeapTree t m}
    {a b c d : A → Fin m} {U : A → Mask t}

def redirect (u : Prog a) (v : Prog b) (w : Prog c) :
    Prog (fun x => Tree.redirect (a x) (b x) (c x)) :=
  branch (eq .index w u) v w

def contract (p : Prog B) (e : Prog a) (u : Prog b) (v : Prog c) :
    Prog (fun x => (B x).contract (a x) (b x) (c x)) :=
  tree (p.verts.erase u) (p.edges.erase e)
    (table m (redirect u.lift v.lift (p.src.lift.read right)))
    (table m (redirect u.lift v.lift (p.dst.lift.read right)))
    (table m (xor (p.shade.lift.read right) ((p.side.read e).lift.read right)))
    p.side (table t (redirect u.lift v.lift (p.pos.lift.read right))) p.len

def collapse (p : Prog B) (e : Prog a) :
    Prog (fun x => (B x).collapse (a x)) := by
  let hit := both (p.edges.member e) (eq .nat (p.len.read e) (low 0))
  refine (branch hit (contract p e (p.src.read e) (p.dst.read e)) p).cast ?_
  intro x
  simp [Tree.collapse,Tree.zeroEdges]

def collapseAll (p : Prog B) : Prog (fun x => (B x).collapseAll (List.finRange m)) :=
  forward m p (collapse right left.snd)

def opposite (p : Prog B) (v : Prog a) (e : Prog b) :
    Prog (fun x => (B x).opposite (a x) (b x)) :=
  branch (eq .index (p.src.read e) v) (p.dst.read e) (p.src.read e)

def concentrate (p : Prog B) (e : Prog a) (f : Prog b) :
    Prog (fun x => (B x).concentrate (a x) (b x)) :=
  tree p.verts p.edges p.src p.dst p.shade p.side p.pos
    (table m (branch (eq .index right e.lift) (low 0)
      (branch (eq .index right f.lift)
        ((p.len.read e).plus (p.len.read f)).lift (p.len.lift.read right))))

def suppress (p : Prog B) (v : Prog a) (e : Prog b) (f : Prog c) :
    Prog (fun x => (B x).suppress (a x) (b x) (c x)) :=
  (concentrate p e f).bind (contract right e.lift v.lift (opposite p v e).lift)

def prune (p : Prog B) (u : Prog U) (v : Prog a) :
    Prog (fun x => (B x).prune (U x) (List.finRange m) (a x)) := by
  let test := both (p.verts.member v)
    (both (eq .nat (p.degree v) (low 2)) (eq .nat (p.number u v) (low 0)))
  let incidentMask := p.incident v
  let e := incidentMask.seq (seek copy)
  let f := (incidentMask.lift.erase right).seq (seek copy)
  let body := option e p (option f p.lift (suppress p.lift.lift v.lift.lift left.snd right))
  exact branch test body p

def pruneAll (p : Prog B) (u : Prog U) :
    Prog (fun x => (B x).pruneAll (U x) (List.finRange m)) :=
  forward m p (prune right u.lift.lift left.snd)

def normalize (p : Prog B) (u : Prog U) :
    Prog (fun x => (B x).normalize (U x) (List.finRange m)) :=
  pruneAll (collapseAll p) u

def normalization (t m : ℕ) :=
  normalize (left (A:=HeapTree t m) (B:=Mask t)) right

end FastLDMI.Numeric.Machine.Prog
