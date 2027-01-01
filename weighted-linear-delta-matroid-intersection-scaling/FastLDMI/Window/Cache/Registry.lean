import FastLDMI.Window.Cache.PreviewProof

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

def delay (D : Data V K) (C : Clerk V K) (z : Trace V) (s : State V K) (q : V → ℤ) (cut : V → ℕ) :=
  5*Fintype.card V + Fintype.card V * (∑ h, anchor C z h) + ∑ j, dormant D s q cut j

theorem overhead_sum (C : Clerk V K) (z : Trace V) (D : Data V K) (s : State V K)
    (q : V → ℤ) (cut : V → ℕ) :
    ∑ h, overhead C z D s q cut h = delay D C z s q cut := by
  simp only [overhead,sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.cast_id,
    ← Finset.mul_sum,additional]
  have k := Finset.sum_fiberwise univ D.hub (dormant D s q cut)
  have w := Finset.sum_fiberwise univ D.hub (fun _ => (1:ℕ))
  unfold family
  simp only [sum_const,smul_eq_mul,Nat.cast_id,mul_one,card_univ] at w ⊢
  rw [k,w,delay]
  omega

omit [Fintype V] in
theorem fill_variable {A : Type} {f : V → Result A} {c : V → ℕ}
    (v : Index V) (a : A) (t : ∀ i, (f i).cost ≤ c i) :
    (v.fill a f).value = (fun i => (f i).value) ∧
    (v.fill a f).cost ≤ 8+7*v.len+(v.list.map c).sum := by
  letI : Fintype V := Fintype.ofList v.list v.contains
  have m (i) : (f i).cost ≤ ∑ i, c i :=
    (t i).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))
  refine ⟨(v.fill_spec a _ _ (fun _ => rfl) m).1,?_⟩
  rw [v.cost,← Index.list_sum _ v.nodup,v.complete]
  exact Nat.add_le_add_left (Finset.sum_le_sum (fun _ _ => t _)) _

def Notebook.evaluate (y : Notebook V K) (C : Clerk V K) (p : Keys V)
    (w : V → Record V) (g : V → ℕ) (keep : V → Bool) :=
  let r := y.agenda.index.fill (reset V) (y.summary C p w g keep)
  (⟨r.value,r.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.jump,.read,.write]⟩ : Result (V → Record V))

theorem Warm.evaluate (u₀ : Warm C z E M q c p κ n P R s y (fun i => (w i).cut))
    (a : Archive E D (C.plan z E) g w) (b : Compass C z E D g keep) :
    let x := y.evaluate C p w g keep
    Registry D s g x.value ∧
    x.cost ≤ 21+7*Fintype.card V+unit κ*delay D C z s q (headCut C y keep w) := by
  have t := u₀.summary a b
  obtain ⟨v,m⟩ := fill_variable y.agenda.index (reset V) (fun i => (t i).2.2)
  rw [← Index.list_sum _ y.agenda.index.nodup,y.agenda.index.complete,
    ← Finset.mul_sum,overhead_sum,y.agenda.index.length] at m
  simp only [Notebook.evaluate,v,steps,List.length_nil,List.length_cons]
  exact ⟨⟨fun i => (t i).1,fun i => (t i).2.1⟩,by omega⟩

end
end FastLDMI.Gliding
