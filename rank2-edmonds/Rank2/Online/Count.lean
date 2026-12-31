import Rank2.Online.Visit

/-! Work-certified cardinality and insertion for the multiset-backed
representation of finite sets. Each test uses only address keys. -/
set_option autoImplicit false
namespace Rank2.Online
variable {I : Type}

def lengthRun : List I → Run ℕ
  | [] => .step 0 8
  | _::l =>
    let t := lengthRun l
    ⟨t.val+1,t.work+12,0⟩

theorem lengthRun_eq (l : List I) :
    lengthRun l = .step l.length (12*l.length+8) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [lengthRun,ih,List.length_cons,Run.step,Nat.mul_succ]

def measure (s : Finset I) : Run ℕ :=
  Quot.liftOn s.val lengthRun (fun l r h => by rw [lengthRun_eq,lengthRun_eq,h.length_eq])

theorem measure_eq (s : Finset I) : measure s = .step s.card (12*s.card+8) := by
  rcases s with ⟨s,hs⟩
  revert hs
  refine Quot.inductionOn s (fun l _ => ?_)
  exact lengthRun_eq l

theorem measure_work (s : Finset I) : (measure s).work ≤ listCost 1 s.card := by
  have h := Nat.mul_le_mul_right (s.card+1) (show 2 ≤ limit s.card by unfold limit;omega)
  rw [measure_eq,listCost,Nat.mul_assoc 512]
  dsimp only [Run.step]
  omega

variable [Address I]

def memberRun (i : I) : List I → Run Bool
  | [] => .step false 8
  | j::l =>
    let t := memberRun i l
    ⟨Address.key i == Address.key j || t.val,t.work+16,0⟩

theorem memberRun_ok (i : I) (l : List I) :
    ((memberRun i l).val=true ↔ i ∈ l) ∧
      (memberRun i l).work=16*l.length+8 ∧ (memberRun i l).peak=0 := by
  induction l with
  | nil => simp [memberRun,Run.step]
  | cons j l ih =>
    simp only [memberRun,Bool.or_eq_true,beq_iff_eq,Address.equal,ih.1,ih.2.1,
      List.mem_cons,List.length_cons,Nat.mul_succ]
    simp

theorem memberRun_perm (i : I) {l r : List I} (h : l.Perm r) :
    memberRun i l = memberRun i r := by
  obtain ⟨hl,hw,hz⟩ := memberRun_ok i l
  obtain ⟨hr,hv,hx⟩ := memberRun_ok i r
  have he : (memberRun i l).val=(memberRun i r).val :=
    Bool.eq_iff_iff.mpr (hl.trans (h.mem_iff.trans hr.symm))
  have he' : (memberRun i l).work=(memberRun i r).work := by rw [hw,hv,h.length_eq]
  have he'' : (memberRun i l).peak=(memberRun i r).peak := hz.trans hx.symm
  generalize memberRun i l = p at *
  generalize memberRun i r = q at *
  cases p;cases q
  congr

def member (i : I) (s : Finset I) : Run Bool :=
  Quot.liftOn s.val (memberRun i) (fun _ _ h => memberRun_perm i h)

theorem member_ok (i : I) (s : Finset I) :
    ((member i s).val=true ↔ i ∈ s) ∧
      (member i s).work=16*s.card+8 ∧ (member i s).peak=0 := by
  rcases s with ⟨s,hs⟩
  revert hs
  refine Quot.inductionOn s (fun l _ => ?_)
  exact memberRun_ok i l

def addFresh (i : I) (s : Finset I) : Run (Finset I) :=
  let t := member i s
  let z := if h : t.val then s else Finset.cons i s (fun hi => h ((member_ok i s).1.mpr hi))
  ⟨z,t.work+16,0⟩

theorem addFresh_eq [DecidableEq I] (i : I) (s : Finset I) :
    (addFresh i s).val = insert i s := by
  unfold addFresh
  dsimp only
  split
  · exact (Finset.insert_eq_of_mem ((member_ok i s).1.mp (by assumption))).symm
  exact Finset.cons_eq_insert ..

theorem addFresh_work (i : I) (s : Finset I) :
    (addFresh i s).work ≤ listCost 1 s.card := by
  have h := Nat.mul_le_mul_right (s.card+1) (show 2 ≤ limit s.card by unfold limit;omega)
  simp only [addFresh,(member_ok i s).2.1,listCost,Nat.mul_assoc 512]
  omega

end Rank2.Online
