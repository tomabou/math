import NR15.Line.End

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

theorem collision (h : Slot D₀ p (idOf f₀)) (x : Export J f₀ a)
    (s : Pending J p a₀ f₁ b) (u : ¬Kept J p a₀ f₁ b) :
    p.key (key f₀) ≠ p.key (key f₁) := by
  intro y
  have e := s.exclusive u _ y
  rw [x.named,s.named] at e
  have z := D₀.inj x.small s.small e
  have t := s.agree
  rw [s.named,←z] at t
  exact active_key t s.live (h (not_lt.mp fun q => u (.inl (z ▸ q))))

namespace Trip

variable (tr : Trip J g box s₀ f₀ f₁ a b i k w₀ root L)
include tr

theorem cuts (m : Match J g) (v : ¬Present R (cap g.lo a)) : ¬Short R a D₀.cut := by
  rw [←m.lo]
  intro z;rw [restricted tr.pure.1 z] at v
  exact v tr.live

theorem prepare (m : Match J g) (t : Takes g a w₀.map f₁) :
    ∃ p, Init J w₀.map p i ∧
      Signal J p (box.log w₀.base) (J.cfg.target f₀) f₁ (cap g.lo a) b := by
  have x := tr.alpha m
  have y : Slot D₀ w₀.map (idOf (J.cfg.target f₀)) := tr.alphaId.symm ▸ tr.empty
  by_cases u : Present R (cap g.lo a)
  · obtain ⟨p,e,z⟩ := propose x y u tr.atPoint.ok.1
    refine ⟨p,tr.alphaId ▸ e,tr.pending.reset e,x,fun _ => z,fun n => (n u).elim,
      z.matchLog,fun n => ⟨u,?_⟩⟩
    rw [e.key]
    exact collision y x tr.pending fun w => n (w.later e.top.next (.refl _))
  have h := x.empty u
  obtain ⟨p,e,z,_⟩ := assignName x y h b
  refine ⟨p,tr.alphaId ▸ e,tr.pending.reset e,x,fun n => (u n).elim,fun _ => z,
    fun w => (tr.atPoint.ok.1.free (y h) w).elim,?_⟩
  exact fun n => (n ((tr.allow t m (tr.cuts m u)).later e.top.next (.refl _))).elim

theorem reject (m : Match J g) (t : Takes g a w₀.map f₁) (u : w₀.map.Next o)
    (h : M.bank o T) (r : M.allow o T (key f₁)) (v : Permit D₀ o T i (key f₁))
    (l : o.key (key (J.cfg.target f₀)) = o.key (key f₁))
    (z : ¬Present R (cap g.lo a)) : given J o T (J.cfg.target f₀) := by
  obtain ⟨j,y,k,p⟩ := tr.inside t m (tr.cuts m z)
  have f := v.force r h y (u.link p) k
  have d : D₀.cut ≤ i := tr.alphaId ▸ (tr.alpha m).empty z
  obtain ⟨p,w⟩ := f d
  refine ⟨?_,?_⟩
  · intro _
    change M.charged T (idOf _)
    rw [tr.alphaId];exact p
  intro _ c
  change M.ink (idOf (J.cfg.target f₀)) = true at c
  rw [tr.alphaId] at c
  have q := Full.alias (w c) l.symm
  rw [(tr.alpha m).named] at q
  exact q

theorem grant (m : Match J g) (v : Permit D₀ o T i (key f₁))
    (l : o.key (key (J.cfg.target f₀)) = o.key (key f₁)) :
    Deferred J o T (J.cfg.target f₀) :=
  Permit.defer (tr.alphaId.symm ▸ v.alias l.symm) (tr.alpha m)
end Trip

end Line
end NR15.WP
