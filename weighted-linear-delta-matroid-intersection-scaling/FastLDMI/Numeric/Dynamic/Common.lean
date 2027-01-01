import FastLDMI.Numeric.Dynamic.Trial

/-!
# Timed common increment

The same selected vertex witnesses the width bill and all the estimates
on the trial, successful increment and subsequent normalization.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic.Rules

open Scaling Machine Dispatch Dispatch.Engine

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Cache t m X} {z : Zone} {x y : Node t m X} {a : Clock} {P : Mask m}
    (rules : Rules E A b C u fee)

include rules


theorem common (s : E.System A b) (n : E.Normal x A b) (active : C.active z x) (room : C.height x ≤ E.peak) (flags : E.flagged z x)
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (unit : z.high = true → z.cap = some 1) :
    ∃ y a j δ, E.Common z P x y a ∧ E.Normal y A b ∧ E.Motion b z x y j δ ∧
      C.active z y ∧ C.height y ≤ C.height x + rise E.data.M z ∧
      a.physical + C.reserve z y ≤ C.reserve z x +
        4*fee*(breadth E.data.M u z δ + (if z.high then 0 else j.up + j.down)) := by
  obtain ⟨v₀,a,d,j,test,tr,on,h₀,k₀⟩ := rules.trial s n active room q unit
  have gu : E.Good ⟨x.tree,v₀⟩ A b := ⟨tr.stored,tr.valid⟩
  obtain ⟨v,k,up,ok,eq,val⟩ := s.up gu tr.query tr.width
  obtain ⟨on₁,h₁,k₁⟩ := rules.raise_cost gu on (h₀.trans room) tr.query tr.width up
  change E.views.face v = (E.views.face v₀).raise (x.tree.prices d) at eq
  have gv : E.Good ⟨x.tree.shorten d,v⟩ A b := ⟨ok,val⟩
  obtain ⟨y,c,run,normal,out,norm⟩ := s.align gv
  dsimp only at h₁
  have lim : rise E.data.M z ≤ 2*E.data.M := by unfold rise; split <;> omega
  obtain ⟨on₂,h₂,k₂⟩ := rules.align_cost gv on₁ (by omega) run
  change E.face y = E.views.face v at out
  have l : E.face y = (E.views.face v₀).raise (x.tree.prices d) := out.trans eq
  have ly : E.live y = E.live x := by
    rw [live,l]
    exact tr.live
  obtain ⟨r,size,_,sel,e⟩ := tr.query.chosen
  have common : r ≠ .individual := by intro h; simp [h] at e
  obtain ⟨w,hw⟩ := sel.nonempty tr.query.ready
  have p := common_bill (x:=E.views.face v₀) b tr.valid.shape sel tr.width
    List.mem_finRange common hw
  have whole := tr.events.trans p
  have snap : E.snap y = ((E.views.face v₀).raise (x.tree.prices d)).snap (x.tree.shorten d) := by
    rw [snap,out]
    have e' : (E.views.face v).snap y.tree = (E.views.face v).snap (x.tree.shorten d) :=
      Face.snap_eq norm.kept.equiv
    rw [e',eq]
  rw [← snap] at whole
  refine ⟨y,_,_,_,.go test up run,normal,⟨whole,ly,norm.kept.subset,?_,
    tr.width.pos _ hw,?_,fun L h => tr.width.bound_cap hw h,?_⟩,on₂,by omega,?_⟩
  · intro high
    rw [l,tr.same high]
    exact flags high
  · simp only [Bill.add,Bill.move,Bill.zero,tr.fixed,tr.live,Nat.zero_add,Nat.add_zero]
  · rcases tr.width.advance hw with bound|zero|tight
    · exact Or.inl bound
    · have drop : y.tree.verts.card + (x.tree.shorten d).zeroEdges.card ≤ x.tree.verts.card :=
        norm.drop
      have := card_pos.mpr zero
      exact Or.inr (Or.inl (by omega))
    · rw [l]
      exact Or.inr (Or.inr tight)

  · have t₀ := k₀ w hw
    have t₁ := k₁ w hw
    dsimp only at t₁
    have t₂ := Nat.mul_le_mul_left fee (breadth_least E.data.M u z (d w))
    simp only [Clock.add_physical,Bill.add,Bill.move,Bill.zero,Nat.add_zero,
      Nat.mul_assoc 2,Nat.mul_assoc 4,Nat.mul_add] at t₀ ⊢
    omega


end FastLDMI.Numeric.Dynamic.Rules
