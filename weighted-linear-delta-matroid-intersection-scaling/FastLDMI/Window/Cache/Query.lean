import FastLDMI.Window.Cache.Collect

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

theorem Agenda.Good.cluster {m : V → V} (v : Q.Good m P R) (h : V) :
    (Q.family h).toFinset = Gliding.family m h := by
  ext j; rw [List.mem_toFinset,v.family,family_mem]

def horizon (D : Data V K) (q : V → ℤ) (s : State V K) (h : V) (n : ℕ) :=
  ∑ j ∈ family D.hub h, (scans D q s n j+1)

def Notebook.query (y : Notebook V K) (e : Bank V K) (p : Keys V)
    (g : V → ℕ) (h : V) (w : Record V) :=
  let a := collect g y.state.rank (y.state.inspect e p w.cut) (y.agenda.family h)
  (⟨preferred g y.state.rank y.state.rank w.hit a.value,
    a.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .jump,.read,.write,.read,.read,.read,.jump,.read,.jump,.read,.read,.read,.read,.read,
      .read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.jump,.read,.jump,.read,.read,
      .jump,.read,.read,.jump,.read,.jump,.read,.write]⟩ : Result (Contact V))

private theorem query_cost {a k n m : ℕ}
    (x : a ≤ 3+42*n+(116+2*k)*m) (y : n ≤ m) :
    a + 47 ≤ unit k*(m+1) := by
  simp only [unit,mul_add,add_mul,mul_assoc,mul_one,one_mul] at x ⊢
  omega

theorem Front.query (v : Front C z E M q c p κ n P R s y)
    (b : Interval D s g h b₀) (u : Function.Injective g) :
    Gold s.rank s.last (Roster.now s D) (family D.hub h) g
      (y.query C.now p g h b₀).value ∧
    (y.query C.now p g h b₀).cost ≤ unit κ*(horizon D q s h b₀.cut+1) := by
  have d := v.operating.program
  have k := fun i => d.inspect v.operating.context v.book.now i b₀.cut g
  let l := y.agenda.family h
  obtain ⟨j,a⟩ := collect_ok (l := l) (u := fun i => (116+2*κ)*(scans D q s b₀.cut i+1))
    u (fun i _ => (k i).1) (fun i _ => (k i).2)
  have e : y.state.rank = s.rank := funext d.rank
  simp only [Notebook.query,e]
  refine ⟨finish_interval v.clean.valid b u (j.congr ?_),?_⟩
  · rintro ⟨i,b⟩
    simp only [l,rightOf,family_mem,v.good.family,mem_singleton]
    simp
  have s₁ : l.toFinset = family D.hub h := v.good.cluster _
  have p := v.good.nodup h
  rw [← Index.list_sum _ p,s₁,← Finset.mul_sum] at a
  have n₁ : l.length ≤ horizon D q s h b₀.cut := by
    rw [← List.toFinset_card_of_nodup p,s₁,horizon,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.le_add_left _ _
  exact query_cost a n₁

end
end FastLDMI.Gliding
