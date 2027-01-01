import FastLDMI.Window.Crown.Older

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}
variable [Field K] {q : V → ℤ} {f : V → K} {r : Option V}

structure Final (l : List V) (q : V → ℤ) (f : V → K) (h : V) : Prop where
  present : h ∈ l
  live : f h ≠ 0
  floor : ∀ j ∈ l, f j ≠ 0 → q h ≤ q j
  last : ∀ j ∈ l, f j ≠ 0 → q h = q j → Later l h j

def Chosen (l : List V) (q : V → ℤ) (f : V → K) : Option V → Prop
  | none => ∀ i ∈ l, f i = 0
  | some h => Final l q f h

omit [DecidableEq V] in
theorem no_tail (p : i ∉ l) (u : ∀ j ∈ l, f j ≠ 0 → q i < q j) (a : f i ≠ 0) :
    Final (i::l) q f i := by
  refine ⟨List.mem_cons_self,a,?_,?_⟩
  · intro j m t;rcases List.mem_cons.mp m with rfl|k
    · exact le_rfl
    exact (u _ k t).le
  intro j m t e w
  have y : j = i := (List.mem_cons.mp m).resolve_right (fun k => (u _ k t).ne e)
  subst j
  exact p ((List.cons_sublist_cons.mp w).subset List.mem_cons_self)

omit [DecidableEq V] in
theorem Final.prevail (e : Final l q f i) (t : h ∉ l)
    (b : f h ≠ 0 → q i ≤ q h) : Final (h::l) q f i := by
  refine ⟨List.mem_cons_of_mem _ e.present,e.live,?_,?_⟩
  · intro j k a; rcases List.mem_cons.mp k with rfl|w
    · exact b a
    exact e.floor _ w a
  intro j v a s z
  rcases List.sublist_cons_iff.mp z with y|⟨l,w,_⟩
  · exact e.last _ (y.subset (by simp : j ∈ [i,j])) a s y
  have g := (List.cons.inj w).1
  exact t (g ▸ e.present)

variable [DecidableEq K]

def better (q : V → ℤ) (f : V → K) (i : V) (r : Option V) : Option V :=
  if f i = 0 then r else match r with
  | none => some i
  | some h => if q i < q h then some i else some h

omit [DecidableEq V] in
theorem Chosen.better (x : Chosen l q f r) (u : i ∉ l) :
    Chosen (i::l) q f (Crown.better q f i r) := by
  cases r with
  | none =>
    have v : ∀ j ∈ l, f j = 0 := x
    by_cases b : f i = 0
    · simpa [Chosen,Crown.better,b] using v
    rw [Crown.better,if_neg b]
    exact no_tail u (fun j h t => (t (v j h)).elim) b
  | some h =>
    have v : Final l q f h := x
    by_cases b : f i = 0
    · rw [Crown.better,if_pos b]
      exact v.prevail u (fun t => (t b).elim)
    rw [Crown.better,if_neg b]
    by_cases a : q i < q h
    · simp only [if_pos a]
      exact no_tail u (fun j k t => a.trans_le (v.floor j k t)) b
    simp only [if_neg a]
    exact v.prevail u (fun _ => le_of_not_gt a)

end Crown

end
end FastLDMI.Gliding
