import NR15.Line.Handling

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

/-- An old address containing a column supported entirely below the block
can be forwarded without expanding that column locally. -/
structure Plain (J : Zone D₀ X) (p : Atlas R V A) (x : Film F) (a : Col F) : Prop where
  lazy : Back.lazy x = true
  old : idOf x ∈ leaders V M.old
  link : p.key (key x) = p.key (idOf x)
  full : A (idOf x) = a

def Kept (J : Zone D₀ X) (p : Atlas R V A) (l : Log F) (x : Film F) (a : Col F) :=
  idOf x < D₀.cut ∨ idOf x ∈ l.used ∨ Plain J p x a

structure Saved (J : Zone D₀ X) (p : Atlas R V A) (l : Log F)
    (x : Film F) (a : Col F) : Prop extends Target J p l x a where
  keep : Kept J p l x a

def Solo (p : Atlas R V A) (i : ℕ) := ∀ j, p.key j = p.key i → j = i

structure Pending (J : Zone D₀ X) (p : Atlas R V A) (l : Log F)
    (x : Film F) (a : Col F) : Prop extends Target J p l x a where
  exclusive : ¬Kept J p l x a → Solo p (key x)

theorem Saved.pending (e : Saved J p a₀ f₀ a) : Pending J p a₀ f₀ a :=
  ⟨e.toTarget,fun y => (y e.keep).elim⟩

theorem Plain.later (e : Plain J p f₀ a) (h : p.Next q) : Plain J q f₀ a :=
  {e with link := h.link e.link}

theorem Kept.later (e : Kept J p a₀ f₀ a) (h : p.Next q) (l : a₀.Rises a₁) :
    Kept J q a₁ f₀ a := e.imp_right fun r => r.imp (fun w => l.sub w) (fun w => w.later h)

theorem Saved.later (e : Saved J p a₀ f₀ a) (h : p.Next q) :
    Saved J q a₀ f₀ a := ⟨e.next h,e.keep.later h (.refl _)⟩

theorem Target.Same (e : Target J p a₀ f₀ a) (t : Target J p a₀ f₁ b)
    (v : idOf f₀ = idOf f₁) (w : idOf f₀ ∈ a₀.used) : J.fill f₀ = J.fill f₁ := by
  have r : a₀.data (idOf f₀) = J.fill f₀ := e.matchLog w
  have u : a₀.data (idOf f₁) = J.fill f₁ := t.matchLog (show idOf f₁ ∈ a₀.used from v ▸ w)
  rw [←r,v,u]

theorem Pending.fixed (e : Pending J p a₀ f₀ a) (t : Saved J p a₀ f₁ b)
    (v : idOf f₀ = idOf f₁) : J.fill f₀ = J.fill f₁ := by
  by_cases h : idOf f₀ < D₀.cut
  · simp [Zone.fill,←v,h]
  by_cases w : idOf f₀ ∈ a₀.used
  · exact e.Same t.toTarget v w
  have r := (t.keep.resolve_left (by rwa [←v])).resolve_left (by rwa [←v])
  have u : Kept J p a₀ f₀ a := by
    by_contra l
    have z := e.exclusive l (idOf f₁)
      (r.link.symm.trans (by rw [e.named,t.named,v]))
    rw [←v,e.named,Level.extra (not_lt.mp h)] at z
    have m := D₀.sep
    have y := e.small
    omega
  have s := (u.resolve_left h).resolve_left w
  simp [Zone.fill,s.lazy,r.lazy,v]

theorem Pending.vacant (e : Pending J p a₀ f₀ a) (u : ¬Kept J p a₀ f₀ a)
    (h : j ∈ V) : p.key j ≠ p.key (key f₀) := by
  intro v
  have m : D₀.cut ≤ idOf f₀ := not_lt.mp fun z => u (.inl z)
  have t := e.exclusive u j v
  rw [e.named,Level.extra m] at t
  have w := D₀.sep
  have l := M.small j h
  omega

theorem Pending.other (e : Pending J p a₀ f₀ a) (u : ¬Kept J p a₀ f₀ a)
    (t : Saved J p a₀ f₁ b) : p.key (key f₁) ≠ p.key (key f₀) := by
  intro v
  have z := e.exclusive u _ v
  rw [e.named,t.named] at z
  have l := D₀.inj t.small e.small z
  rcases t.keep with h|h|h
  · exact u (.inl (l ▸ h))
  · exact u (.inr (.inl (l ▸ h)))
  exact e.vacant u (M.heads.leaders_iff.mp h.old).1 (h.link.symm.trans v)

end Line
end NR15.WP
