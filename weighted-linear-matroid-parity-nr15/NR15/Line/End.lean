import NR15.Line.Trip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

theorem contained (m : j ∈ g.zone) (z : a j ≠ 0)
    (d : ∀ l ∈ R, l ∉ (p.group i).part → a l = cap g.lo a l) : p.key j = p.key i := by
  obtain ⟨h,t,_⟩ := mem_pane.mp m
  by_contra e
  exact z ((d _ h (fun y => e (Atlas.mem_iff.mp y).2)).trans (ite_eq_right t.not_gt))

theorem row_name (v : Front.Sync g s₀ p) (m : j ∈ g.zone) :
    p.key j = p.key (g.tag (chief s₀ j)) := by
  have h := v.equal _ (Front.Book.index m)
  rw [show g.tag j = j from (g.halt _ (g.window.sub m) (mem_pane.mp m).2.2).1] at h
  exact h.symm

def Takes (g : Front.Book R V A sens) (a : Col F) (p : Atlas R V A) (d : Film F) :=
  ∀ j ∈ g.zone, a j ≠ 0 → p.key j = p.key (key d)

theorem Takes.later (u : Takes g a p f₁) (v : p.Next q) : Takes g a q f₁ :=
  fun j m t => v.link (u _ m t)

namespace Trip

variable (tr : Trip J g box s₀ f₀ f₁ a b i k w₀ root L)
include tr

theorem survey (m : Match J g) : Survey g J.cfg s₀ w₀.row f₀ f₁ i k a w₀.map := by
  refine ⟨tr.actor,m.shape,tr.sync.fit,tr.prior,?_,tr.pure,tr.start⟩
  intro j y h
  obtain ⟨u,s⟩ := muted_iff.mp h
  obtain ⟨_,x,r,c,e⟩ := tr.atPoint.dir.kept _ u
  exact (row_name tr.sync y).trans (r.trans
    (tr.atPoint.dir.same e.toExport tr.pending.toExport x tr.member s))

theorem done (t : Past g w₀.map f₁ i 0 a) : Takes g a w₀.map f₁ :=
  fun _ m z => contained m z (t.final tr.pure tr.top)

theorem inside (t : Takes g a w₀.map f₁) (m : Match J g) (v : ¬Short R a D₀.cut) :
    ∃ j, j ∈ V ∧ j < i ∧ w₀.map.key j = w₀.map.key (key f₁) := by
  unfold Short at v
  push Not at v
  obtain ⟨j,x,r,h⟩ := v
  have y : j ∈ g.zone := mem_pane.mpr ⟨x,m.lo.symm ▸ r,tr.top.index x h⟩
  exact ⟨j,g.window.sub y,tr.low.index x h,t _ y h⟩

theorem allow (t : Takes g a w₀.map f₁) (m : Match J g)
    (v : ¬Short R a D₀.cut) : Kept J w₀.map (box.log w₀.base) f₁ b := by
  obtain ⟨j,h,_,w⟩ := tr.inside t m v
  exact by_contra fun g => tr.pending.vacant g h w

theorem fee (t : Takes g a w₀.map f₁) (m : Match J g) :
    levelFee J (box.log w₀.base) i (idOf f₁) a = extra J (box.log w₀.base) i (idOf f₁) := by
  by_cases z : Short R a D₀.cut
  · unfold levelFee extra;rw [ite_eq_left z]
  let e : Saved J w₀.map (box.log w₀.base) f₁ b := ⟨tr.pending.toTarget,tr.allow t m z⟩
  rw [levelFee_drop z,lift_saved e,extra_of_saved e,add_zero]

theorem alpha (m : Match J g) : Export J (J.cfg.target f₀) (cap g.lo a) := by
  rw [m.lo];exact m.sent tr.actor tr.pure

theorem alphaId : idOf (J.cfg.target f₀) = i := tr.actor.ticket
end Trip

end Line
end NR15.WP
