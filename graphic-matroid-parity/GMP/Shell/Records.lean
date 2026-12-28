import GMP.Shell.Expand

/-!
# Linear-time expansion of a frozen position table
-/

namespace GMP.Shell.Layout

open GMP.Cost GMP.Reduction.ArrayCode

def records (a : Table) (m ℓ : ℕ) :=
  Cost.bind (size a) fun n =>
  Cost.bind (Cost.mul 2 m) fun twice =>
  Cost.bind (Cost.add n m) fun len =>
  Cost.bind (summarize a m ℓ n) fun b =>
  fill Meta.blank len (record a b n twice ℓ)

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]
  {a : E → Table} {m ℓ : E → ℕ}

abbrev RecordArgs := Table × Directory × ℕ × ℕ × ℕ

set_option maxHeartbeats 900000 in
theorem readRecord :
    Reads F (fun z : RecordArgs => record z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  dsimp only [Reads]
  certify_cost

theorem checkedRecords (ha : View F a) (hm : View F m) (hl : View F ℓ) :
    Checked F (fun z => keep z (records (a z) (m z) (ℓ z))) := by
  unfold records
  apply letKeep
  · exact .size ha
  apply letKeep
  · exact .idx .mul (.lit .index 2) (.comp (.fst .arg) hm)
  apply letKeep
  · exact .idx .add (.snd (.fst .arg)) (.comp (.fst (.fst .arg)) hm)
  let T := ((E × ℕ) × ℕ) × ℕ
  have original : View F (fun z : T => z.1.1.1) := by certify_cost
  have first := checkedSummarize (.comp original ha) (.comp original hm)
    (.comp original hl) (.snd (.fst (.fst .arg)))
  have arg : View F (fun z : T × Directory =>
      (a z.1.1.1.1,z.2,z.1.1.1.2,z.1.1.2,ℓ z.1.1.1.1)) :=
    .pair (.comp (.fst (.fst (.fst (.fst .arg)))) ha)
      (.pair (.snd .arg) (.pair (.snd (.fst (.fst (.fst .arg))))
        (.pair (.snd (.fst (.fst .arg))) (.comp (.fst (.fst (.fst (.fst .arg)))) hl))))
  have second := checkedFill (.snd (.fst .arg)) (.lit scalarMeta Meta.blank) (readRecord.focus arg)
  exact .pipe first (.output second (.split (.comp .fst (.comp .fst (.comp .fst .fst))) .arg))

end Syntax

variable {a : Table} {b : Directory} {m ℓ : ℕ}

theorem records_spec (fit : Fits a m ℓ) :
    Built a m ℓ (records a m ℓ).1 ∧ (records a m ℓ).2 ≤ 44+101*a.size+121*m := by
  obtain ⟨h,price⟩ := summarize_spec fit
  let d := (summarize a m ℓ a.size).1
  let f := record a d a.size (2*m) ℓ
  have cost (r) (hr : r < a.size+m) : (f r).2 ≤ 53 := by
    by_cases small : r < a.size
    · exact (record_main fit h small).2
    obtain ⟨H,lim,j,pos,count,eq⟩ := h.cover (not_lt.mp small) hr
    rw [eq]
    exact (record_extra h lim pos count).2
  obtain ⟨sz,contents,c⟩ := fill_spec Meta.blank cost
  have read (r) (hr : r < a.size+m) :
      Meta.readAt (fill Meta.blank (a.size+m) f).1 r = (f r).1 := by
    rw [Meta.readAt,contents r hr]
    rfl
  refine ⟨⟨sz,?_,?_,?_⟩,?_⟩
  · intro r hr
    exact (read r (by omega)).trans (record_main fit h hr).1
  · intro H lim j pos count
    exact (read _ (first_lt pos count)).trans (record_extra h lim pos count).1
  · intro r ge lt
    change r < (fill Meta.blank (a.size+m) f).1.size at lt
    rw [sz] at lt
    exact h.cover ge lt
  · change 1+(1+(1+((summarize a m ℓ a.size).2+
      (fill Meta.blank (a.size+m) f).2+1)+1)+1)+1 ≤ _
    omega

end GMP.Shell.Layout
