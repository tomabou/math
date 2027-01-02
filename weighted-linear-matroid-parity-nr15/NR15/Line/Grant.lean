import NR15.Line.Bill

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

def Deferred (J : Zone D₀ X) (o : Atlas R V A) (T : Caps) (x : Film F) :=
  given J o T x ∨ idOf x ∈ leaders V M.old ∧ o.key (idOf x) = o.key (key x)

theorem Deferred.complete (e : Deferred J o T f₀) (t : Export J f₀ a)
    (w : M.sufficient o T (key f₀)) : given J o T f₀ := by
  rcases e with u|⟨h,r⟩
  · exact u
  exact grant_all (w _ h r) (show M.sufficient o T (D₀.key (idOf f₀)) from t.named ▸ w)

theorem Saved.defer (e : Saved J p a₀ f₀ a) (h : p.Next o)
    (f : Log.Covered D₀ o T a₀) : Deferred J o T f₀ := by
  rcases e.keep with u|u|u
  · exact .inl (grant_real u)
  · have w := f _ u
    change Granted D₀ o T (D₀.token (idOf f₀) (a₀.data (idOf f₀))) at w
    rw [show a₀.data (idOf f₀) = J.fill f₀ from e.matchLog u] at w
    exact .inl w
  exact .inr ⟨u.old,(h.link u.link).symm⟩

theorem allowed_full (e : M.allow o T i) (f : M.bank o T)
    (h : j ∈ leaders V M.old) (r : o.key j = o.key i) (t : M.ink j = true)
    (y : M.charged T j) : M.sufficient o T i := by
  rcases White.split e with u|⟨k,l,w⟩
  · exact u
  have s := Patron.unique f k l.old l.black l.fresh _ h t (r.trans w.symm)
  subst k;exact (l.fresh (t ▸ y)).elim

theorem Deferred.opened (h : Deferred J o T f₀) (v : Deferred J o T f₁)
    (x : Export J f₀ a) (d : Target J o a₀ f₁ b) (n : idOf f₀ ≠ idOf f₁)
    (f : M.bank o T) (c : M.allow o T (key f₀))
    (u : o.key (key f₀) = o.key (key f₁)) : given J o T f₀ := by
  rcases h with r|⟨r,k⟩
  · exact r
  rcases lt_or_ge (idOf f₀) D₀.cut with z|z
  · exact grant_real z
  cases t : M.ink (idOf f₀)
  · refine ⟨fun _ => ?_,fun _ h => (Bool.false_ne_true (t.symm.trans h)).elim⟩
    exact (show M.charged T (idOf f₀) from (show idOf f₀ ∈ T (M.ink (idOf f₀)) by
      rw [t];exact c _ r k t))
  have l := k.trans u
  have field := White.alias c k.symm
  refine Deferred.complete (.inr ⟨r,k⟩) x ?_
  cases t' : M.ink (idOf f₁)
  · exact (field.opened f M.dag M.colored r t (d.agree.as l.symm) (t' ▸ d.pure.2)
      d.live (d.low.up z)).alias k
  rcases lt_or_ge (idOf f₁) D₀.cut with m|m
  · have y := d.before m
    have eq : key f₁ = idOf f₁ := d.named.trans (Level.real m)
    exact allowed_full c f r k t (Patron.funds f _ r _ y.1 (by rwa [← eq]) (m.trans_le z))
  rcases v with v|⟨y,w⟩
  · have e : M.sufficient o T (D₀.key (idOf f₁)) := v.rich m t'
    rw [←d.named] at e
    exact Full.alias e u.symm
  exact allowed_full c f r k t (field.other f r y (w.trans l.symm) n.symm t')

end Line
end NR15.WP
