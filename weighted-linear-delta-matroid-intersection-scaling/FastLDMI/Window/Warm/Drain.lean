import FastLDMI.Window.Warm.Consume

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {L : List (Signed V)} {k₀ : V → ℕ}

theorem Running.drain (r : Running C z E M q c p κ A B k₀ L s y) :
    let x := Notebook.drain C z p k₀ L y
    ∃ t, Running C z E M q c p κ A B k₀ [] t x.value ∧ Evolve D s t ∧
      Progress q s t A B ∧ size s ≤ size t ∧
      x.cost ≤ (L.map (ifLive z (fee C z κ q t))).sum +
        unit κ*(L.length+1+(size t-size s)+rate q s t A B) := by
  induction L generalizing y s with
  | nil =>
    refine ⟨s,r,Evolve.stay _ _,Progress.same ..,le_rfl,?_⟩
    have m := minimum κ
    simp only [Notebook.drain,steps,List.length_nil,List.length_cons,List.map_nil,List.sum_nil,
      rate,Nat.sub_self,mul_zero,add_zero,mul_one,zero_add]
    omega
  | cons i L ih =>
    obtain ⟨j,g,e,h,b,v⟩ := r.consume
    obtain ⟨t,r₁,e₁,h₁,b₁,v₁⟩ := ih g
    obtain ⟨h₂,w⟩ := h.chain h₁
    refine ⟨t,r₁,e.then_go e₁,h₂,b.trans b₁,?_⟩
    have f := fee_le (C := C) (z := z) (κ := κ) (q := q) (e.then_go e₁).persists i
    have l := drain_cost (v.trans (Nat.add_le_add_right (Nat.add_le_add_right f _) _))
      v₁ b b₁
    simp only [Notebook.drain,List.map_cons,List.sum_cons,List.length_cons,w]
    exact l

def makeOrder (v : Index V) (z : Trace V) (k₀ : V → ℕ) :=
  let u := v.add v
  let a := u.value.fill (0:ℤ) (fun i =>
    ⟨event z k₀ i,steps [.read,.jump,.read,.read,.read,.read,.mul,.read,.add,.write]⟩)
  let l := sort a.value u.value.list
  (⟨l.value,u.cost+a.cost+l.cost+steps [.read,.read,.jump,.read,.write,.read,.read,.read,
    .read,.jump,.read,.write,.read,.read,.read,.jump,.read,.write]⟩ : Result (List (Signed V)))

def restrict (z : Trace V) (f : V → ℕ) (i : V) := if z.on i then f i else 0

theorem events_sum (v : Index V) (z : Trace V) (k₀ f : V → ℕ) :
    ((makeOrder v z k₀).value.map (ifLive z f)).sum = ∑ i, restrict z f i := by
  let u := v.add v
  let a := u.value.fill (0:ℤ) (fun i =>
    ⟨event z k₀ i,steps [.read,.jump,.read,.read,.read,.read,.mul,.read,.add,.write]⟩)
  have o := (sort_ok a.value u.value.list).1.1
  have b := Index.list_sum (f := ifLive z f) (o.nodup_iff.mpr u.value.nodup)
  have m : (sort a.value u.value.list).value.toFinset = univ := by
    ext i; exact iff_of_true (List.mem_toFinset.mpr (o.mem_iff.mpr (u.value.contains _))) (mem_univ _)
  rw [m,Fintype.sum_sum_type] at b
  simp only [ifLive,sum_const_zero,add_zero] at b
  exact b.symm

end
end FastLDMI.Gliding
