import NR53.SilentPostCommit
import NR53.SilentPostRank
import NR53.SilentJumpExit

/-! Write a single concrete winner header, including payment for the case when it was not yet materialized. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}

theorem paid_seal (s : Paid F x S T) (a : Paid F x E T)
    (d : Paid F x R T) (l : Paid F x L T) (j : Paid F x J T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => sealHeader (S i) (E i) (R i) (L i) (J i)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (S j).1.1) i).trans (e i)
  have y := paid_exposed s a d j e
  have w := Fixed.var (F:=F) (X:=Dir × ℕ × Header)
  have v := w.snd.snd
  exact ((l.pair d.snd).pair (j.pair y)).thenFixed
    (fixed_put w.fst w.snd.fst (v.fst.pair (v.snd.fst.pair (.bit true)))) g

theorem paid_liftDir (b : Paid F x B T) (u : Paid F x U T)
    (k : Paid F x K T) (i : Paid F x N T) (j : Paid F x J T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun t => liftDir (B t) (U t).1 (U t).2.1 (U t).2.2.1 (K t) (N t) (J t)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (U j).1.1.1) i).trans (e i)
  have q := (b.snd.fst.pair j).thenFixed (Fixed.left.get Fixed.right) g
  have o := (b.snd.fst.pair i).thenFixed (Fixed.left.get Fixed.right) g
  have v := Union.paid_merge u.snd.snd.fst.fst k q o g l
  exact paid_seal (J:=fun i => keyAt (B i) (U i).2.2.1 (K i) (J i)) u.fst u.snd.fst
    u.snd.snd.fst v (paid_key b u.snd.snd.fst k j g l) e

/-! The time to look up one group adds the union depth and the order tree height. A list scan pays for each such lookup. -/
def GroupRate (U : I → Tablet F) (K : I → ℕ) (D : I → Ids) (T : I → ℝ) :=
  Charge K D T ∧ Charge (fun i => Look.toll (K i) (U i)) D T

theorem GroupRate.accessed (g : GroupRate U K D T) (i : I) :
    (access (U i).1.1.1:ℝ) ≤ T i :=
  (Nat.cast_le.mpr (Nat.le_add_left _ (K i))).trans (g.2.height i)

theorem group_stat {f : Header × ℕ → ℕ} (e : GroupRate U K D T)
    (b : Paid F x B T) (u : Paid F x U T) (k : Paid F x K T) (d : Paid F x D T)
    (p : Paid F x P T) (v : Fixed F f) :
    Paid F x (fun i => sweep (D i) (fun j =>
      f (header (B i) (Look.exposed (U i).1 (U i).2.1 (U i).2.2.1) (K i) (j-1),P i))) T := by
  apply (b.pair (u.pair (k.pair (p.pair d)))).seq
  apply paid_sweep (x:=fun i => (B i,U i,K i,P i,D i))
    (f:=fun i j => f (header (B i) (Look.exposed (U i).1 (U i).2.1 (U i).2.2.1)
      (K i) (j-1),P i)) e.2.time e.2.floor Paid.input.snd.snd.snd.snd e.2.length
  let t := fun j : I × ℕ => (Look.toll (K j.1) (U j.1):ℝ)
  have h : Budget t := fun j => e.2.floor j.1
  have a := Paid.input (F:=F) (T:=t)
    (a:=fun j : I × ℕ => ((B j.1,U j.1,K j.1,P j.1,D j.1),j.2))
  have z := a.fst.snd.fst
  have r := paid_header a.fst.fst z.fst z.snd.fst z.snd.snd.fst a.fst.snd.snd.fst
    (a.snd.thenFixed (Fixed.var.dec (.num 1)) h)
    (fun _ => Nat.cast_le.mpr (Nat.le_add_left ..))
    (fun _ => Nat.cast_le.mpr (Nat.le_add_right ..))
  exact (r.pair a.fst.snd.snd.snd.fst).thenFixed v h

/-! Split the charge on a commit into per-neighbor metadata traffic and physical scalar requests, plus insertion. -/
def postRate (p : Tablet F) (q : Index) (k i ℓ : ℕ) :=
  (degree q (i+1)+2)*(k + lengthFee p.1 ℓ)

theorem post_parts (p : Tablet F) (q : Index) (k i ℓ : ℕ) :
    k ≤ postRate p q k i ℓ ∧ lengthFee p.1 ℓ ≤ postRate p q k i ℓ ∧
      bill p.1 ℓ q i ≤ postRate p q k i ℓ := by
  have m : k + lengthFee p.1 ℓ ≤ postRate p q k i ℓ :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨(Nat.le_add_right ..).trans m,(Nat.le_add_left ..).trans m,
    Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)⟩

theorem post_groups (B : I → Data F) (h : ∀ i, 1 ≤ K i)
    (e : ∀ i, (postRate (U i) (Q i) (K i) (N i) (ℓ i):ℝ) ≤ T i) :
    GroupRate U K (fun i => contactsAt (B i) (U i) (Q i) (K i) (N i)) T := by
  have l (i) : (contactsAt (B i) (U i) (Q i) (K i) (N i)).1 + 1 ≤
      degree (Q i) (N i+1)+2 := Nat.succ_le_succ neighbor_length
  have u (i) : K i ≤ Look.toll (K i) (U i) := Nat.le_add_right ..
  refine ⟨⟨h,fun i => le_trans ?_ (e i)⟩,⟨fun i => (h i).trans (u i),fun i => le_trans ?_ (e i)⟩⟩
  · unfold postRate
    norm_cast
    exact Nat.mul_le_mul (l i) (Nat.le_add_right ..)
  · unfold postRate
    norm_cast
    exact Nat.mul_le_mul (l i) (Nat.add_le_add_left (Nat.le_add_right ..) _)

/-! Compute the actual neighbor list from exactly the ray returned by the charged correction procedure. -/
theorem paid_contacts (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (n : Paid F x N T)
    (y : Paid F x (fun i => corrected (asOffice (B i) (U i)) (K i) (N i)) T)
    (g : Budget T) (e : ∀ i, (bill (U i).1 (ℓ i) (Q i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => contactsAt (B i) (U i) (Q i) (K i) (N i)) T := by
  have a := paid_ask (B:=B) h b u.fst r w y q n g e
  exact (n.pair a.snd).thenFixed ((Fixed.left.inc (.num 1)).pushId Fixed.right) g

end NR53.Reserve.Splice
