import Rank2.Forest.Screening

/-! Charged test of the ordered components. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Screening
open Code Run
open scoped Classical

variable {I K : Type} {A : Wire} {F : I → Bool → Prop} {U : Finset I}
    {single e : Bool} {size fee : I → ℕ} {i : I} {r : Reply I}
    {l : List I} {q : I → Code A Flag}

def walk (single : Bool) (q : I → Code A Flag) :
    List I → Flow A (fun _ : Reply I => A)
  | [] => .label ⟨∅,∅⟩
  | i::l =>
    let f := walk single q l
    .branch (q i)
      (if single then .label (.only i) else f.bind fun r => .label (r.push i true))
      (f.bind fun r => .label (r.push i false))

def screen (single : Bool) (q : I → Code A Flag) (U : Finset I) (size : I → ℕ) :=
  walk single q (ordered U size)

variable [Field K] [DecidableEq K] {g : Gauge K} {a : A K} {h w : ℕ}

def Answer (single : Bool) (size fee : I → ℕ) (F : I → Bool → Prop) (U : Finset I)
    (a : A K) (r : Reply I) (y : A K) (w : ℕ) :=
  Correct single size F U r ∧ y = a ∧ w ≤ ∑ i ∈ r.seen, fee i

theorem step (hl : Flows g (walk single q l) a (Answer single size fee F l.toFinset a) h)
    (hi : i ∉ l) (hle : ∀ j ∈ l, size i ≤ size j) (he : F i e)
    (hs : single = true → e = false) (hw : w+1 ≤ fee i) :
    Flows g ((walk single q l).bind fun r => Flow.label (r.push i e)) a
      (fun r y t => Answer single size fee F (i::l).toFinset a r y (w+1+t)) h := by
  refine Flows.bind_same hl ?_
  rintro r y t ⟨hr,rfl,ht⟩
  have hu : i ∉ l.toFinset := by simpa using hi
  have hn : i ∉ r.seen := fun hi => hu (hr.tested hi)
  rw [List.toFinset_cons]
  refine Flows.label ⟨hr.push hu (by simpa using hle) he hs,rfl,?_⟩
  simp only [Reply.push,Finset.sum_insert hn]
  omega

theorem walked (hl : l.Nodup) (ho : l.Pairwise (fun i j => size i ≤ size j))
    (hq : ∀ i ∈ l, ∃ e j, Meets ((q i).run (height g) a) e j h ∧ j+1 ≤ fee i ∧ F i e) :
    Flows g (walk single q l) a (Answer single size fee F l.toFinset a) h := by
  induction l with
  | nil =>
    rw [walk,List.toFinset_nil]
    exact Flows.label ⟨Correct.empty ..,rfl,Nat.zero_le _⟩
  | cons i l ih =>
    rw [walk]
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hle,ho⟩ := List.pairwise_cons.mp ho
    obtain ⟨e,j,hq',hj,he⟩ := hq i (by simp)
    have hh := ih hl ho fun j hj => hq j (List.mem_cons_of_mem _ hj)
    refine (Flows.branch (b := h) hq' ?_).weaken (by omega)
    cases e
    · exact step hh hi hle he (fun _ => rfl) hj
    · cases single
      · exact step hh hi hle he (by simp) hj
      · rw [List.toFinset_cons]
        exact Flows.label ⟨Correct.only he,rfl,by simpa [Reply.only] using hj⟩

theorem screened
    (hq : ∀ i ∈ U, ∃ e j, Meets ((q i).run (height g) a) e j h ∧ j+1 ≤ fee i ∧ F i e) :
    Flows g (screen single q U size) a (Answer single size fee F U a) h := by
  obtain ⟨hu,hn,ho⟩ := ordered_as U size
  have hh := walked (single := single) hn ho fun i hi =>
    hq i (hu ▸ List.mem_toFinset.mpr hi)
  rw [hu] at hh
  exact hh

end Rank2.Forest.Screening
