import FastLDMI.Window.Cache.NotifyProof

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

theorem claim_sum (u : Notice D w s t) (l : List V) :
    (l.map (claim D t w)).sum ≤ (l.map (claim D s w)).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (u.claim _) ih

theorem Seen.cover (v : Seen M q c p R g w l s d) (o : e.Serves D κ) :
    let y := Desk.coverAll e p w l d
    ∃ t, Seen M q c p R g w [] t y.value ∧ Notice D w s t ∧
      y.cost ≤ 4 + unit κ*(l.length+Fintype.card V*(l.map (claim D s w)).sum) := by
  induction l generalizing d s with
  | nil =>
    refine ⟨s,v,Notice.refl ..,?_⟩
    simp [Desk.coverAll,steps]
  | cons h l ih =>
    obtain ⟨j,u,x,t⟩ := v.notify o
    obtain ⟨r,a,b,y⟩ := ih u
    refine ⟨r,a,x.trans b,?_⟩
    have z := y.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (claim_sum x l)) _)) _)
    simp only [Desk.coverAll,steps,List.length_cons,List.length_nil,List.map_cons,List.sum_cons]
    rw [show l.length+1+Fintype.card V*(claim D s w h + (l.map (claim D s w)).sum) =
      (1 + Fintype.card V*claim D s w h) + (l.length + Fintype.card V*(l.map (claim D s w)).sum)
      by rw [mul_add]; omega,mul_add]
    omega

/-- On all dormant axes the answer is now negative. Write these entries
with one linear pass. Newly activated group names are preserved. -/
def Desk.clear (d : Desk V K) (v : Index V) (m : V → V) :=
  let x := v.fill none (fun i => (⟨if d.mode m i = .off then none else d.memo i,steps [
    .read,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,.read,.jump,
    .read,.jump,.read,.read,.read,.write]⟩ : Result (Option (Option V))))
  (⟨{d with memo := x.value},x.cost+steps [.read,.read,.read,.read,.jump,.read,.write,
    .read,.read,.read,.read,.read,.read,.write,.write]⟩ : Result (Desk V K))

theorem Seen.clear (r : Seen M q c p R g w [] s d) (v : Index V) :
    Operating M q c p univ univ s (d.clear v D.hub).value ∧
      (d.clear v D.hub).cost ≤ 23+27*v.len := by
  let f (i : V) := (⟨if d.mode D.hub i = .off then none else d.memo i,20⟩ : Result (Option (Option V)))
  obtain ⟨b,t⟩ := v.fill_spec none f (fun i => if s.mode i = .off then none else d.memo i)
    (by intro i; simp [f,r.plays.mode]) (n := 20) (fun _ => le_rfl)
  have u := r.plays
  refine ⟨⟨r.valid,⟨u.owner,u.kind,u.stamp,u.side,u.coeff,?_,u.last,u.tape⟩,
    Region.full r.valid.valid⟩,?_⟩
  · change Desk.Cache (v.fill none f).value _ _
    rw [b]
    refine ⟨?_,?_⟩
    · intro i _ a
      have t : ¬s.seen i = true := fun x => List.not_mem_nil (r.todo _ ⟨a,x⟩)
      simp [a,Desk.record,t]
    intro i x
    have g : s.mode (s.tag i) ≠ .off := by
      rw [State.mode,r.valid.valid.shape.fix]; exact x
    rw [if_neg g,u.memo.active _ x]
  change (v.fill none f).cost+15 ≤ _
  omega

end
end FastLDMI.Gliding
