import FastLDMI.Global.Legal.Trial

/-! # The selected width pays for the corresponding raise and normalization -/

open Finset LDMI LDMI.Check
namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling Machine Numeric.Dynamic
noncomputable section

variable {t m fee u : ℕ} {I K X : Type} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {C : Dynamic.Cache t m X} {z : Zone} {w : Window}
    {x x₀ base y v : Node t m X} {a c : Clock} {P : Mask m}
    {e : Event} {es : List Event} {p : Panel} {ps : List Panel}
    {q j : Bill} {r : Route m} {δ f α : ℕ}

variable (s : E.Dimensions) (ops : E.Access A b C u fee)

include ops

theorem Access.call_raise {d : Fin m → ℕ} (g : E.Good x A b)
    (ready : C.ready z x) (room : C.height x ≤ E.peak)
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (wd : x.tree.Width (E.face x).chart P false (x.tree.limit z.cap (List.finRange m)) d)
    (unit : z.high = true → z.cap = some 1) :
    ∃ v a, E.Up P false d x ⟨x.tree.shorten d,v⟩ a ∧
      E.views.ok (x.tree.shorten d) v ∧ E.views.face v = (E.face x).raise (x.tree.prices d) ∧
      Valid A b (x.tree.shorten d) (E.views.face v) ∧
      C.active z ⟨x.tree.shorten d,v⟩ ∧
      C.height ⟨x.tree.shorten d,v⟩ ≤ C.height x + rise E.data.M z ∧ ∀ i ∈ P,
      a.physical + C.reserve z ⟨x.tree.shorten d,v⟩ ≤
        C.reserve z x + fee*breadth E.data.M u z (d i) := by
  obtain ⟨v,k,h,ok,e,on,ht,cost⟩ := ops.raise g ready room q wd unit
  obtain ⟨_,_,_,sel,_⟩ := q.chosen
  exact ⟨v,_,.go h,ok,e,by
    rw [e]; exact g.valid.raise List.mem_finRange sel.independent wd,on,ht,by
    simpa only [upClock,Clock.add_physical,Clock.fields,Clock.value,Clock.call,Nat.zero_add]
      using cost⟩

theorem Access.common (n : E.Normal x A b) (active : C.active z x) (room : C.height x ≤ E.peak) (flags : E.flagged z x)
    (q : Query E.data x.tree (E.face x) P false z.cap)
    (unit : z.high = true → z.cap = some 1) :
    ∃ y a j δ, E.Common z P x y a ∧ E.Normal y A b ∧ E.Motion b z x y j δ ∧
      C.active z y ∧ C.height y ≤ C.height x + rise E.data.M z ∧
      a.physical + C.reserve z y ≤ C.reserve z x +
        4*fee*(breadth E.data.M u z δ + (if z.high then 0 else j.up + j.down)) := by
  obtain ⟨v₀,a,d,j,test,tr,on,h₀,k₀⟩ := ops.trial n active room q unit
  have gu : E.Good ⟨x.tree,v₀⟩ A b := ⟨tr.stored,tr.valid⟩
  obtain ⟨v,k,up,ok,eq,val,on₁,h₁,k₁⟩ :=
    ops.call_raise gu on (h₀.trans room) tr.query tr.width unit
  change E.views.face v = (E.views.face v₀).raise (x.tree.prices d) at eq
  have gv : E.Good ⟨x.tree.shorten d,v⟩ A b := ⟨ok,val⟩
  dsimp only at h₁
  have lim : rise E.data.M z ≤ 2*E.data.M := by unfold rise; split <;> omega
  obtain ⟨y,c,run,normal,out,norm,on₂,h₂,k₂⟩ := ops.active_align gv on₁ (by omega)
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
end
end FastLDMI.Numeric.Dispatch.Engine
