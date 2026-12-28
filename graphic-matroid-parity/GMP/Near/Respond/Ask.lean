import GMP.Near.Respond.Sound

/-!
# Charged query with the public input and output format
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Partition GMP.Reduction.ArrayCode

abbrev Request (k : ℕ) := (Near.Source k × Partition.State k) × Row k

def call {k : ℕ} (y : Request k) :=
  problem (expand (y.1.1,y.1.2.1)) y.1.2.2 y.2

def answer (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :=
  Fixed.pass (read F f k) (reply F f k)

def ask (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) (v : Request k) :=
  answer F f k (call v)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

theorem checkedAnswer (f : Bool) (k : ℕ) : Checked F (fun v => keep v (answer F f k v)) :=
  checkedPass (checkedRead f k) (checkedReply f k)

abbrev Split (k : ℕ) := ((ExtraData k × Cascade.Directory.Context) × Cascade.Directory.State) × Row k

theorem checkedCall {k : ℕ} {p : Problem k → Run Reply}
    (ok : Checked F (fun v => keep v (p v))) :
    Checked F (fun v : Request k => keep v (p (call v))) := by
  have a : Move F (fun y : Request k => (((y.1.1,y.1.2.1),y.1.2.2),y.2)) :=
    .split .unassoc .arg
  have b : Move F (fun y : Split k => (y.1.1.1,(y.1.1.2,y.1.2),y.2)) := by certify_cost
  have c : Move F (fun y : ExtraData k × Problem k => (((y.1,y.2.1.1),y.2.1.2),y.2.2)) := by
    certify_cost
  have front := Move.comp a (.comp (.split (.split (moveContext k) .arg) .arg) b)
  have back := Move.comp c (.comp (.split (.split (moveBack k) .arg) .arg) (.split .assoc .arg))
  exact checkedFocus (p := p) front back (fun _ => rfl) ok

theorem checkedAsk (f : Bool) (k : ℕ) : Checked F (fun v => keep v (ask F f k v)) :=
  checkedCall (p := answer F f k) (checkedAnswer f k)

end Syntax

variable {k A B : ℕ} {f : Bool} {z : Both k} {w : Cascade.Directory.State}
    {g : Graph} {q : Row k}

theorem compose {p : Problem k → Run Values} {r : Data k → Run Reply}
    (h : Indexed f z g w)
    (a : let t := p (problem z w q)
      Solved f (problem z w q,t.1) z.1.1.R z.1.1.config.K ∧ t.2 ≤ A*(z.x.H+1))
    (b : ∀ v, Sent f v (r v).1 ∧ (r v).2 ≤ B*(v.1.z.x.H+1)) :
    let v := Fixed.pass p r (problem z w q)
    Answer f z.1.1.1 g q v.1 ∧ v.1.size = factor f k*(z.x.H+1) ∧
      v.2 ≤ (A+B+1)*(z.x.H+1) := by
  let t := problem z w q
  let v := (t,(p t).1)
  obtain ⟨sent,cost⟩ := b v
  have model : Match f z g v (r v).1 := ⟨h.toPhysicalGraph,rfl,a.1,sent⟩
  have eq := sent.size.trans (size_eq f v)
  simp only [Fixed.pass,Cost.bind]
  refine ⟨model.answer,eq,?_⟩
  change (r v).2 ≤ B*(z.x.H+1) at cost
  have work : (p t).2 ≤ A*(z.x.H+1) := a.2
  change (p t).2+(r v).2+1 ≤ _
  simp only [Nat.add_mul]
  omega

theorem answer_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ (z : Both k) g w q, Indexed f z g w → Legal z.1.1.1.1.1 z.1.1.R q →
      let v := answer F f k (problem z w q)
      Answer f z.1.1.1 g q v.1 ∧ v.1.size = factor f k*(z.x.H+1) ∧
        v.2 ≤ C*(z.x.H+1) := by
  obtain ⟨A,a⟩ := read_spec F f k
  obtain ⟨B,b⟩ := reply_spec F f k
  refine ⟨A+B+1,?_⟩
  intro z g w q h valid
  exact compose (p := read F f k) (r := reply F f k) h (a _ _ _ (valid_problem h valid)) b

end GMP.Near.Respond
