import Rank2.Extension.Serial

/-!
Stateful tabulation. For a nonempty table the first computed value
initializes every slot. Remaining entries are evaluated once and overwritten.
This also works when the output wire does not have a default value. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {c : ℕ} {k : Kit I}
  {A B C : Wire}
variable {ι : Type} [Fintype ι]

namespace Machine

def fill [DecidableEq ι] (q : ι → Machine I A B) (d : ι) :
    List ι → Machine I A (Table ι B)
  | [] => (q d).seq (.pair .fst (.tab fun _ => .snd))
  | j::l =>
    Code.keep (fill q d l)
      (Code.keep (.seq (.pair (.seq .snd .fst) (.seq .fst .snd)) (q j))
        (.pair (.seq .snd .fst) (.write (.seq .fst (.seq .snd .snd)) (.addr j) (.seq .snd .snd))))

def tabulate (q : ι → Machine I A B) : Machine I A (Table ι B) := by
  classical
  exact if h : Nonempty ι then
    fill q h.some (Finset.univ.erase h.some).toList
  else Code.pair .fst (.tab fun j => (q j).seq .snd)

end Machine
namespace Sim
variable {p : ι → Code A B} {q : ι → Machine I A B}

theorem fill [DecidableEq ι] (hp : ∀ j, Sim s c (p j) (q j)) (d : ι) (l : List ι)
    (hl : l.Nodup) (hd : d ∉ l) (E : Sq I K) (x : (encode I A) K)
    (u : I → A L) (hE : s.Valid E) (hx : ∀ i, s.Live E i → Rel s i A x (u i)) :
    let r := exec (Machine.fill q d l) (E,x)
    let J := insert d l.toFinset
    s.Valid r.val.1 ∧ ∀ i, s.Live r.val.1 i → s.Live E i ∧
      (∀ j ∈ J, Rel s i B (r.val.2 j) (exec (p j) (u i)).val) ∧
      r.work ≤ Fintype.card ι*2 + ∑ j ∈ J, (c*(exec (p j) (u i)).work+2) := by
  induction l with
  | nil =>
    have h := hp d E x u hE hx
    rw [Machine.fill]
    refine ⟨h.1,fun i hi => ?_⟩
    obtain ⟨h1,h2,h3⟩ := h.2 i hi
    refine ⟨h1,fun j hj => ?_,?_⟩
    · have he : j = d := by simpa using hj
      subst j
      exact h2
    · simp only [exec,Code.run,Run.tab,Run.pure,bind_work,add_zero,zero_add,
        List.toFinset_nil,insert_empty_eq, Finset.sum_singleton,Finset.sum_const,
        Finset.card_univ,smul_eq_mul]
      unfold exec at h3
      omega
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    have hne : d ≠ j ∧ d ∉ l := by simpa using hd
    have he : j ∉ insert d l.toFinset := by simp [hne.1.symm,hj]
    have h := ih hl hne.2
    let r := exec (Machine.fill q d l) (E,x)
    have a := hp j r.val.1 x u h.1 (fun i hi => hx i (h.2 i hi).1)
    rw [Machine.fill]
    refine ⟨a.1,fun i hi => ?_⟩
    obtain ⟨ha,hb,hc⟩ := a.2 i hi
    obtain ⟨hl',hm,hw⟩ := h.2 i ha
    refine ⟨hl',?_,?_⟩
    · intro t ht
      change Rel s i B (Function.update r.val.2 j (exec (q j) (r.val.1,x)).val.2 t) _
      by_cases hh : t = j
      · subst t
        rw [Function.update_self]
        exact hb
      · rw [Function.update_of_ne hh]
        apply hm
        simpa [hh] using ht
    · simp only [exec,Code.run,Run.pure,Run.step,bind_val,bind_work,zero_add,add_zero]
      change r.work + ((exec (q j) (r.val.1,x)).work + 2) ≤ _
      rw [List.toFinset_cons,Finset.insert_comm,Finset.sum_insert he]
      change r.work ≤ _ at hw
      simp only [exec] at hw hc ⊢
      omega


theorem tabulate (hc : 2 ≤ c) (hp : ∀ j, Sim s c (p j) (q j)) :
    Sim s c (.tab p) (Machine.tabulate (A := A) (B := B) q) := by
  classical
  intro E x u hE hx
  unfold Machine.tabulate
  split
  next h =>
    let d := h.some
    let l := (Finset.univ.erase d).toList
    have hd : d ∉ l := by simp [l]
    have he : insert d l.toFinset = Finset.univ := by simp [l]
    have hw := fill hp d l (Finset.nodup_toList _) hd E x u hE hx
    dsimp only at hw
    rw [he] at hw
    refine ⟨hw.1,fun i hi => ?_⟩
    obtain ⟨hl,hy,hd'⟩ := hw.2 i hi
    refine ⟨hl,fun j => hy j (Finset.mem_univ _),hd'.trans ?_⟩
    change _ ≤ c * ∑ j, ((exec (p j) (u i)).work + 2)
    rw [← show ∑ _j : ι, 2 = Fintype.card ι * 2 by simp,← Finset.sum_add_distrib,
         Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Nat.mul_add]
    omega
  next h =>
    let _ : IsEmpty ι := not_nonempty_iff.mp h
    refine ⟨hE,fun i hi => ⟨hi,fun j => isEmptyElim j,?_⟩⟩
    simp [exec,Code.run,Run.tab,Run.pure]

end Sim
end Rank2.Extension
