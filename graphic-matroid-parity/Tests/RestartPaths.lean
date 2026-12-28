import Tests.Nineteen
import Tests.RestartPivots

/-!
# Certifying the two completed trees of the restart example

The flag is false before the first gain and true after it. The graph
is `Nineteen.Revisit.Full`. Each original slot carries its own edge
occurrence, including the parallel copies. Vertex 99 is the extra
root. Only the specified completion edges are added.

The two lists of paths in `RestartPivots` are checked against these
edges. Root routes certify the cuts. Deleting a tree edge separates
precisely the vertices whose root routes contain that edge from the
ones whose routes omit it. This gives a uniqueness proof for the
lists of slots, including their order.
-/

namespace GMP.RestartPaths

open Nineteen Nineteen.Revisit RestartPivots RestartPivots.Slot

set_option maxRecDepth 4096

deriving instance ReflBEq, LawfulBEq for Slot

def pair (i : Fin 57) : Duo :=
  match i.val with
  | 0 => (C0,C1)
  | 1 => (D0,D1)
  | 2 => (G0,G1)
  | 3 => (X0,X1)
  | 4 => (Z0,Z1)
  | 5 => (V0,V1)
  | 6 => (A0,A1)
  | 7 => (B0,B1)
  | 8 => (F0,F1)
  | 9 => (E0,E1)
  | 10 => (L0,L1)
  | 11 => (Y0,Y1)
  | 12 => (U0,U1)
  | 13 => (W0,W1)
  | 14 => (N0,N1)
  | j => if j < 55 then spoke (j-14) else if j = 55 then (Rg0,Rg1) else (Ri0,Ri1)

def name (e : Place) : Slot := if e.2 then (pair e.1).2 else (pair e.1).1

private def label : Slot → Fin 57
  | C0 | C1 => 0
  | D0 | D1 => 1
  | G0 | G1 => 2
  | X0 | X1 => 3
  | Z0 | Z1 => 4
  | V0 | V1 => 5
  | A0 | A1 => 6
  | B0 | B1 => 7
  | F0 | F1 => 8
  | E0 | E1 => 9
  | L0 | L1 => 10
  | Y0 | Y1 => 11
  | U0 | U1 => 12
  | W0 | W1 => 13
  | N0 | N1 => 14
  | P j _ => ⟨min (14+j) 56, by omega⟩
  | Rg0 | Rg1 => 55
  | Ri0 | Ri1 => 56
  | _ => 0

private def side : Slot → Bool
  | C1 | D1 | G1 | X1 | Z1 | V1 | A1 | B1 | F1 | E1 | L1 | Y1 | U1 | W1 | N1
  | Rg1 | Ri1 => true
  | P _ b => b
  | _ => false

def owner (t : Slot) : Place := (label t,side t)

def ends : Slot → ℕ × ℕ
  | s0 => (99,0)
  | s5 => (99,5)
  | s8 => (99,8)
  | sg => (99,15)
  | sh => (99,16)
  | si => (99,17)
  | sj => (99,18)
  | t => let z := Full.edge (owner t)
         (z.1.val,z.2.val)

def sources (f : Bool) : List Slot :=
  if f then [s5,s8,sh,si,sj] else [s0,s5,s8,sg,sh,si,sj]

def chosen (f : Bool) (i : Fin 57) : Bool :=
  if i.val < 15 then
    if f then [2,3,4,7,9,12,13].contains i.val else i.val < 6
  else i.val < 55

def mask (f : Bool) := includeSpokes (if f then middle else start)

theorem chosen_spec : ∀ f i, chosen f i = true ↔ i ∈ mask f := by decide

theorem names : ∀ e : Place, owner (name e) = e ∧
    ends (name e) = ((Full.edge e).1.val,(Full.edge e).2.val) := by
  rintro ⟨i,b⟩
  revert i b
  decide

/-- The equality test discards non-graph slots in the total decoder. -/
def Allowed (f : Bool) (t : Slot) : Prop :=
  t ∈ sources f ∨ (name (owner t) = t ∧ chosen f (owner t).1 = true)

instance (f : Bool) (t : Slot) : Decidable (Allowed f t) := by
  unfold Allowed
  infer_instance

theorem allowed_iff (f : Bool) (t : Slot) :
    Allowed f t ↔ t ∈ sources f ∨ ∃ e : Place, e.1 ∈ mask f ∧ name e = t := by
  refine or_congr Iff.rfl ⟨fun h => ⟨owner t,(chosen_spec f _).mp h.2,h.1⟩,?_⟩
  rintro ⟨e,he,rfl⟩
  rw [(names e).1]
  exact ⟨rfl,(chosen_spec f _).mpr he⟩

/-- Candidate paths toward the root. -/
def route (f : Bool) (v : ℕ) : List Slot :=
  let z := if f then [G1,B0,s5] else [s0]
  match v with
  | 0 => z
  | 1 => (if f then E1 else C0) :: z
  | 2 => (if f then B1 else C1) :: z
  | 3 => if f then U0 :: Z1 :: z else D0 :: z
  | 4 => (if f then E0 else D1) :: z
  | 5 => [s5]
  | 6 => if f then [B0,s5] else G1 :: z
  | 7 => G0 :: z
  | 8 => [s8]
  | 9 => X0 :: z
  | 10 => X1 :: z
  | 11 => Z0 :: z
  | 12 => Z1 :: z
  | 13 => (if f then U1 else V0) :: z
  | 14 => (if f then W1 else V1) :: z
  | 15 => if f then [W0,sh] else [sg]
  | 16 => [sh]
  | 17 => [si]
  | 18 => [sj]
  | 99 => []
  | n => P ((n-17)/2) ((n-17)%2 == 1) :: z

private def Step (f : Bool) (t : Slot) (a b : ℕ) : Prop :=
  route f a = t :: route f b ∧ t ∉ route f b

private instance (f : Bool) (t : Slot) (a b : ℕ) : Decidable (Step f t a b) := by
  unfold Step
  infer_instance

private def Oriented (f : Bool) (t : Slot) : Prop :=
  Step f t (ends t).1 (ends t).2 ∨ Step f t (ends t).2 (ends t).1

private instance (f : Bool) (t : Slot) : Decidable (Oriented f t) := by
  unfold Oriented
  infer_instance

private theorem original : ∀ f (e : Place), chosen f e.1 = true → Oriented f (name e) := by
  rintro f ⟨i,b⟩
  revert f i b
  decide

private theorem added : ∀ f, ∀ t ∈ sources f, Oriented f t := by decide

private theorem oriented {f : Bool} {t : Slot} (h : Allowed f t) : Oriented f t := by
  rcases h with a | ⟨eq,b⟩
  · exact added f t a
  simpa only [eq] using original f (owner t) b

def Incident (t : Slot) (a : ℕ) : Prop := a = (ends t).1 ∨ a = (ends t).2

instance (t : Slot) (a : ℕ) : Decidable (Incident t a) := by
  unfold Incident
  infer_instance

def other (t : Slot) (a : ℕ) := if a = (ends t).1 then (ends t).2 else (ends t).1

/-- Follow a list of tree edges and never revisit a departed vertex. -/
def Simple (f : Bool) (a b : ℕ) : List Slot → Prop
  | [] => a = b
  | t :: ts => Allowed f t ∧ Incident t a ∧ (∀ u ∈ ts, ¬ Incident u a) ∧
      Simple f (other t a) b ts

instance (f : Bool) (a b : ℕ) (ts : List Slot) : Decidable (Simple f a b ts) := by
  induction ts generalizing a with
  | nil => exact inferInstanceAs (Decidable (a = b))
  | cons t ts ih =>
    letI := ih (other t a)
    exact inferInstanceAs (Decidable (Allowed f t ∧ Incident t a ∧
      (∀ u ∈ ts, ¬ Incident u a) ∧ Simple f (other t a) b ts))

theorem connected : ∀ f (v : Fin 100), Simple f v.val 99 (route f v.val) := by decide

def paths (f : Bool) := if f then freshPath else path

private theorem witness : ∀ f (e : Place), chosen f e.1 = false →
    Simple f (Full.edge e).1.val (Full.edge e).2.val (paths f (name e)) := by
  rintro f ⟨i,b⟩
  revert f i b
  decide

private theorem empty : ∀ f (e : Place), chosen f e.1 = true → paths f (name e) = [] := by
  rintro f ⟨i,b⟩
  revert f i b
  decide

variable {f : Bool} {a b : ℕ} {ts us : List Slot}

/-- Along a tree edge t the cut indexed by z changes sides exactly
when z is t. This also rules out a loop among the tree edges. -/
private theorem cut {t : Slot} (h : Allowed f t) (ha : Incident t a) (z : Slot) :
    (z ∈ route f a ↔ z ∈ route f (other t a)) ↔ z ≠ t := by
  have move : Step f t a (other t a) ∨ Step f t (other t a) a := by
    by_cases e : a = (ends t).1
    · rw [other,ite_eq_left e,e]
      exact oriented h
    rw [other,ite_eq_right e,Or.resolve_left ha e]
    exact Or.symm (oriented h)
  rcases move with ⟨eq,ne⟩ | ⟨eq,ne⟩
  · rw [eq,List.mem_cons]
    by_cases hz : z = t
    · subst z
      simp [ne]
    simp [hz]
  rw [eq,List.mem_cons]
  by_cases hz : z = t
  · subst z
    simp [ne]
  simp [hz]

/-- Edge membership in a path is forced by the two endpoints. -/
theorem separates (p : Simple f a b ts) (z : Slot) :
    z ∈ ts ↔ ¬ (z ∈ route f a ↔ z ∈ route f b) := by
  induction ts generalizing a with
  | nil =>
    change a = b at p
    subst b
    simp
  | cons t ts ih =>
    rw [Simple] at p
    obtain ⟨ht,ha,avoid,tail⟩ := p
    have h := cut ht ha z
    have g := ih tail
    rw [List.mem_cons]
    by_cases eq : z = t
    · subst z
      have none : t ∉ ts := fun mem => avoid _ mem ha
      tauto
    tauto

/-- The only edge incident with the start vertex must be first. -/
theorem unique (p : Simple f a b ts) (q : Simple f a b us) : ts = us := by
  induction ts generalizing a us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      have impossible := (separates p u).mpr ((separates q u).mp (by simp))
      cases impossible
  | cons t ts ih =>
    have mem := (separates q t).mpr ((separates p t).mp (by simp))
    cases us with
    | nil => cases mem
    | cons u us =>
      rw [Simple] at p q
      have eq := (List.mem_cons.mp mem).resolve_right (fun h => q.2.2.1 _ h p.2.1)
      subst u
      exact congrArg (List.cons t) (ih p.2.2.2 q.2.2.2)

/-- Every vertex has a unique simple path to the added root. -/
theorem rooted (f : Bool) (v : Fin 100) (ts : List Slot) :
    Simple f v.val 99 ts ↔ ts = route f v.val := by
  refine ⟨fun p => unique p (connected f v),?_⟩
  rintro rfl
  exact connected f v

/-- The exact ordered tree path for every non-tree occurrence, with
the endpoints read from the 99-vertex instance. -/
theorem certified (f : Bool) (e : Place) (h : e.1 ∉ mask f) (ts : List Slot) :
    Simple f (Full.edge e).1.val (Full.edge e).2.val ts ↔ ts = paths f (name e) := by
  have p := witness f e (Bool.eq_false_iff.mpr (mt (chosen_spec f e.1).mp h))
  refine ⟨fun g => unique g p,?_⟩
  rintro rfl
  exact p

theorem tree_row {t : Slot} (h : Allowed f t) : paths f t = [] := by
  rcases (allowed_iff f t).mp h with src | ⟨e,he,rfl⟩
  · exact (by decide : ∀ g, ∀ u ∈ sources g, paths g u = []) f t src
  exact empty f e ((chosen_spec f _).mpr he)

/-- In the original graph, without completion edges, each real vertex
lies at distance at most two from vertex 0. Use ordinary labels for
the six branches whose initial parents were completion edges. -/
private def toward (v : Fin 99) : Place :=
  owner (match v.val with
    | 5 => F0
    | 8 => L0
    | 15 => Rg0
    | 16 => W0
    | 17 => Ri0
    | 18 => N0
    | _ => (route false v.val).headD C0)

private theorem radius : ∀ v : Fin 99, v ≠ 0 →
    let z := Full.edge (toward v)
    z.2 = v ∧ (z.1 = 0 ∨ Full.edge (toward z.1) = (0,z.1)) := by decide

theorem graph_connected (v : Fin 99) :
    v = 0 ∨ ∃ e : Place, Full.edge e = (0,v) ∨
      ∃ u : Fin 99, ∃ d : Place, Full.edge d = (0,u) ∧ Full.edge e = (u,v) := by
  by_cases h : v = 0
  · exact .inl h
  obtain ⟨y,x|via⟩ := radius v h
  · exact .inr ⟨toward v,.inl (Prod.ext x y)⟩
  exact .inr ⟨toward v,.inr ⟨_,_,via,Prod.ext rfl y⟩⟩

/-- A contact used by the pivot calculation is one exactly when the
non-tree edge crosses the cut indexed by the tree slot. -/
theorem contact (f : Bool) (e : Place) (h : e.1 ∉ mask f) {t : Slot}
    (ht : Allowed f t) :
    fundamental (paths f) t (name e) = true ↔
      ¬ (t ∈ route f (Full.edge e).1.val ↔ t ∈ route f (Full.edge e).2.val) := by
  have p := (certified f e h _).mpr rfl
  rw [fundamental,tree_row ht]
  change (paths f (name e)).contains t = true ↔ _
  exact List.contains_iff_mem.trans (separates p t)

end GMP.RestartPaths
