import FastLDMI.Window.Charge.Schedule

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree.Match Arms.Dag MM Blocking.Emit Star Scan Polar Polar.Port Arbor
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {t : Finset V} {x y : Store V K} {D E : Data V K}
  {f : V → K} {z : Trace V} {w l : List V}

variable [DecidableEq K]

/-- The heavy list remains in original order. The lengths are paid traversals. -/
def seek (b e : Bank V K) (z : Trace V) (f : V → K) (i : V) (w l : List V) : Result (List V) :=
  let a := Seq.count w
  let c := Seq.count l
  let y := chunks [false,true] l (b.fetch e z f i) (c.value+1) (a.value+1) w
  let q := match y.value with
    | none => []
    | some r => r.pairs
  let s := permitList b.hub q
  ⟨s.value,a.cost+c.cost+y.cost+s.cost + steps [
    .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.write,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.add,.read,.add,
    .read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.write]⟩

def toll (κ a c : ℕ) := 700000000000*(κ+1)*(c+1)*(a+c+1)

private theorem limit_seek {j k a c : ℕ} (h : j ≤ (κ+50+1)*limit c a)
    (q : k ≤ 14+21*(c+1)) :
    3+5*a+(3+5*c)+j+k+33 ≤ toll κ a c := by
  unfold limit at h
  unfold toll
  nlinarith [Nat.zero_le (κ*a),Nat.zero_le (κ*c),Nat.zero_le (κ*c*c),Nat.zero_le (κ*c*a),
    Nat.zero_le (c*a)]

theorem seek_ok {b e : Bank V K} (g : b.Serves D κ) (u : e.Serves E κ)
    (a : Alt D.B) (n : (w++l).Nodup) (p : ∀ j ∈ w, D.hub j = h)
    (k : ∃ d, d ⊆ w.toFinset ∪ l.toFinset ∧ Complete (showTest D E z f i) d) :
    let q := seek b e z f i w l
    q.value.Nodup ∧ q.value.length ≤ 2*(l.length+1) ∧ q.cost ≤ toll κ w.length l.length ∧
      ∃ d, d ⊆ w.toFinset ∪ l.toFinset ∧ Complete (showTest D E z f i) d ∧
        q.value.toFinset = spread D.hub d := by
  have x := probe_unique D E z f i p
  obtain ⟨r,m⟩ := Bill.blocks (u:=[false,true]) (by simp) le_rfl n
    (Nat.lt_succ_self _) x (g.reads u z f i) (duplicate_alt _ a _ _)
  have e₀ : [false,true].toFinset = univ := by ext v; cases v <;> simp
  rw [e₀] at r
  obtain ⟨v,v₀,h₁,h₂,h₃,h₄⟩ := decode_win x r k
  have y : Distinct D.hub v.pairs.toFinset := by
    unfold Complete showTest at h₃
    dsimp only at h₃
    rw [pack_probes,packed] at h₃
    exact h₃.1
  have y₀ : Distinct b.hub v.pairs.toFinset := by rw [g.hub]; exact y
  obtain ⟨k₁,k₂,k₃,k₄⟩ := permitList_spec h₁ y₀
  simp only [seek,Seq.count_eq,v₀]
  rw [g.hub] at k₂
  refine ⟨k₁,by rw [k₃]; gcongr,limit_seek m (k₄.trans (by gcongr)),_,h₂,h₃,?_⟩
  rw [← g.hub]
  rw [← g.hub] at k₂
  exact k₂

end
end FastLDMI.Gliding
