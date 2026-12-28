import GMP.Near.Bins.Initialize

/-!
# Scheduling the numerical state

The queue is computed once. Its owners and references are shared
by all copies. Each copy then has its own array section of selected
links. The reference directory is built independently from the
same prefix lengths.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Schedule := (Queue × Prefix.Links) × Prefix.Directory
abbrev Data (E : Type) := (Epoch × ℕ) × E

variable {E : Type}

def route (g : Gate E) (v : Data E × Queue) := links g ((v.1.1.1,v.2,v.1.1.2),v.1.2)

def schedule (g : Gate E) : Data E → Run Schedule :=
  Fixed.both (Fixed.stage (fun v : Data E => queue v.1.1) (route g))
    (fun v => outer v.1)

theorem checkedRoute (g : Gate E) : Checked Bit (fun v => keep v (route g v)) := by
  have pre : Move Bit (fun v : Data E × Queue => ((v.1.1.1,v.2,v.1.1.2),v.1.2)) := by
    certify_cost
  have post : Move Bit (fun v : Wire E × Prefix.Links =>
      ((((v.1.1.1,v.1.1.2.2),v.1.2),v.1.1.2.1),v.2)) := by certify_cost
  exact .output (.input pre (checkedLinks g)) post

theorem checkedSchedule (g : Gate E) :
    Checked Bit (fun v => keep v (schedule g v)) :=
  checkedBoth (checkedStage (checkedLeft (checkedLeft checkedQueue)) (checkedRoute g))
    (checkedLeft checkedOuter)

def effort (x : Epoch) (L P : ℕ) :=
  fuel x + L*heads x + L*slots x*(P+1) + 1

structure Scheduled {x : Epoch} (R : Rule x) (s : Schedule) : Prop where
  queued : Queued x s.1.1
  routed : Routed R s.1.1 s.1.2
  outer : Outer R s.2

private theorem decision_le (B C m : ℕ) : m*(B+C) ≤ (B+1)*(m*(C+1)) := by
  rw [Nat.mul_left_comm (B+1) m]
  exact Nat.mul_le_mul_left m (by rw [Nat.mul_succ,Nat.succ_mul]; omega)

private theorem pack_cost {A B C D m f v q r t L : ℕ} (queue : q ≤ A*f)
    (link : r ≤ B+m*(B+C)) (out : t ≤ D*(v+1)) (eq : L = f+v+m*(C+1)+1) :
    q+r+1+(t+0+1)+1 ≤ (A+(B+1)+D+B+3)*L := by
  have a := queue.trans (Nat.mul_le_mul_left A (show f ≤ L by omega))
  have b := (decision_le B C m).trans (Nat.mul_le_mul_left (B+1)
    (show m*(C+1) ≤ L by omega))
  have c := out.trans (Nat.mul_le_mul_left D (show v+1 ≤ L by omega))
  have d : B ≤ B*L := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem schedule_spec (g : Gate E) :
    ∃ K, ∀ x (R : Rule x) (S : Snapshot E) P e,
      Correct x → Testing R S g P → S.valid e →
      let z := schedule g ((x,R.copies),e)
      Scheduled R z.1 ∧ z.2 ≤ K*effort x R.copies P := by
  obtain ⟨A,qa⟩ := queue_spec
  obtain ⟨B,rb⟩ := links_spec g
  obtain ⟨D,fd⟩ := outer_spec
  refine ⟨A+(B+1)+D+B+3,?_⟩
  intro x R S P e ok test valid
  obtain ⟨q,qcost⟩ := qa x ok
  obtain ⟨r,rcost⟩ := rb _ R _ S P e ok q test valid
  obtain ⟨f,fcost⟩ := fd x R ok
  simp only [schedule,Fixed.both,Fixed.stage,route,Cost.bind,ret,keep]
  refine ⟨⟨q,r,f⟩,?_⟩
  exact pack_cost (L := effort x R.copies P) qcost rcost fcost rfl

end GMP.Near.Bins
