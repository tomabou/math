import FastLDMI.Arms.Coordinates.Pack

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # A sequential gather and an indexed scatter

A physical address list represents a finite set; each visited address
is distinct. A scatter allocates only the written entries. Its zero
extension outside that address list is used only for denotations.
-/
variable {p : Fin n → V} {l : List (Fin n)}

section
omit [Fintype V]

def collect (p : Fin n → V) (test : Fin n → Bool) :
    List (Fin n) → Measured (List V)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | i :: l =>
    let r := collect p test l
    if test i then
      ⟨p i :: r.result,r.time+steps [.read,.jump,.read,.read,.jump,.read,
        .read,.jump,.read,.write,.write,.add,.write]⟩
    else ⟨r.result,r.time+steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,.write]⟩

omit [DecidableEq V] in
theorem collect_time (p : Fin n → V) (test : Fin n → Bool) (l : List (Fin n)) :
    (collect p test l).time ≤ 3 + 13*l.length := by
  induction l with
  | nil => simp [collect,steps]
  | cons i l ih =>
    cases z : test i <;> simp [collect,z,steps] <;> omega

omit [DecidableEq V] in
theorem collect_result (p : Fin n → V) (test : Fin n → Bool) (l : List (Fin n)) :
    (collect p test l).result = (l.filter test).map p := by
  induction l with
  | nil => rfl
  | cons i l ih => cases z : test i <;> simp [collect,z,ih]

def select (p : Fin n → V) (test : Fin n → Bool) : Measured (Finset V) :=
  let r := collect p test (List.finRange n)
  ⟨r.result.toFinset,r.time + steps [.read,.jump,.read,.write]⟩

theorem select_time (p : Fin n → V) (test : Fin n → Bool) :
    (select p test).time ≤ 7 + 13*n := by
  have t := collect_time p test (List.finRange n)
  rw [List.length_finRange] at t
  simp only [select,steps,List.length_cons,List.length_nil]
  omega

theorem select_eq (p : Fin n → V) (test : Fin n → Bool) :
    (select p test).result = (univ.filter fun i => test i).image p := by
  ext v
  simp [select,collect_result]

theorem select_order (d : Axis V) (s : Finset V)
    (test : Fin (order d s).length → Bool) :
    (collect (point d s) test (List.finRange _)).result =
      order d (select (point d s) test).result := by
  let q := (select (point d s) test).result
  have r : q ⊆ s := by
    intro v m
    rw [show q = _ from select_eq _ _] at m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    rw [point,compact_result]
    exact mem_order.mp (List.get_mem _ _)
  have u (i : Fin (order d s).length) :
      decide ((point d s) i ∈ q) = test i := by
    have eq : Function.Injective (point d s) := by
      intro i j e
      rw [point,compact_result] at e
      exact Fin.ext (by rw [← List.get_idxOf (order_nodup d s) i,e,
        List.get_idxOf (order_nodup d s) j])
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,show q = _ from select_eq _ _]
    simp [eq.eq_iff]
  rw [collect_result,order_filter d r]
  have m : (List.finRange _).map (point d s) = order d s := by
    rw [point,compact_result,List.map_get_finRange]
  conv_rhs => arg 2;rw [← m]
  simp [List.filter_map,Function.comp_def,u]

def scatter (p : Fin n → V) (a : Fin n → K) : List (Fin n) → Measured (V → K)
  | [] => ⟨0,steps [.read,.jump,.write]⟩
  | i :: t =>
    let r := scatter p a t
    ⟨Function.update r.result (p i) (a i),
      r.time+steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.write,.write]⟩

theorem scatter_time (p : Fin n → V) (a : Fin n → K) (l : List (Fin n)) :
    (scatter p a l).time = 3 + 10*l.length := by
  induction l <;> simp [scatter,steps, *]
  omega

theorem scatter_hit (e : Function.Injective p) (a : Fin n → K) {i : Fin n}
    (u : i ∈ l) : (scatter p a l).result (p i) = a i := by
  induction l with
  | nil => simp at u
  | cons j l ih =>
    by_cases b : i = j
    · subst j; simp [scatter]
    simp [scatter,e.ne b,ih ((List.mem_cons.mp u).resolve_left b)]

theorem scatter_miss (a : Fin n → K) (k : ∀ i, v ≠ p i) :
    (scatter p a l).result v = 0 := by
  induction l <;> simp [scatter, *]

theorem scatter_result (e : Function.Injective p) (a : Fin n → K) :
    (scatter p a (List.finRange _)).result = expand p a := by
  ext v
  by_cases z : ∃ i, p i = v
  · obtain ⟨i,rfl⟩ := z
    rw [scatter_hit e a (List.mem_finRange _),expand,Finset.sum_apply,
      sum_eq_single_of_mem _ (mem_univ i)]
    · simp
    intro j _ n
    simp [e.ne n.symm]
  push Not at z
  rw [scatter_miss a (fun i => (z i).symm),expand,Finset.sum_apply]
  symm; exact sum_eq_zero (fun i _ => by simp [(z i).symm])

end

end FastLDMI.Arms.Coordinates
