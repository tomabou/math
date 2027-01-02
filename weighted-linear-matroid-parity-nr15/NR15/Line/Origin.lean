import NR15.Line.Protocol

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

structure Bottom (d : Level M) : Prop where
  frame : Source.Valid R V M.hue M.conf.2
  low : ∀ i ∈ R \ V, i < d.cut
  high : ∀ i ∈ V, d.cut ≤ i

def nameSet (d : Level M) (T : Caps) : Caps := fun b => (T b).image d.key

def origin (d : Level M) : Station d Unit (Log F) where
  see := fun _ => ()
  log := id
  sound := fun _ _ => True
  cover := fun _ _ _ => True
  budget := fun p _ T _ => (assets M.conf p (nameSet d T) + maxDelay M.conf) * M.scale

theorem Bottom.no_old (e : Bottom D₀) (x : Letter D₀ p x₁ a) :
    D₀.cut ≤ ticket x₁ := by
  by_contra! h
  exact h.not_ge (e.high _ (x.before h).1)

theorem Bottom.letter (e : Bottom D₀) (x : Letter D₀ p x₁ a) :
    Source.Leaf p M.hue x₁ a := by
  refine ⟨x.agree,x.live,x.kind.symm ▸ x.pure,
    fun i h => x.low _ (M.dag.sub h) (e.high i h),?_⟩
  intro i h
  have l := (x.after (e.no_old x)).eq
  rw [← l,cap,ite_eq_left (e.low _ h)]

theorem Bottom.issued (e : Bottom D₀) (x : Letter D₀ p x₁ a) (h : Granted D₀ o T x₁) :
    Issued (nameSet D₀ T) x₁ := by
  unfold Issued nameSet
  rw [x.kind,x.named]
  exact mem_image_of_mem _ (h.paid (e.no_old x))

theorem origin_behavior (e : Bottom D₀) (B : ℕ) :
    Behavior (transducer F M.conf B) (origin D₀) := by
  refine ⟨transducer_relay.laws,fun _ => transducer_relay,
    fun u h => ⟨u.1.later h.next,trivial⟩,
    fun _ h _ _ => Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (assets_mono h.next _ _) _),?_⟩
  intro p u x y a b r L root h i d
  rcases Source.compare M.dag e.frame d (e.letter i.one) (e.letter i.two)
      i.one.number i.two.number B with ⟨q,t,k,z,v,w,j⟩|⟨t,k,z,v,w⟩
  · refine .inl ⟨q,u.send D₀ x y,t,k,z,
      ⟨w.1,fun _ _ => retained w i.one.active i.two.active⟩,w.2.1,v,
      ⟨(i.valid h.1).later w.1,trivial⟩,rfl,?_⟩
    intro o T _ _ g f
    refine ⟨⟨i.covered g.1 f.1,trivial⟩,?_⟩
    have t := j _ (e.issued i.one f.1.1) (e.issued i.two f.1.2)
    apply le_add_right
    dsimp only [origin]
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine .inr ⟨p,(),t,k,z,.refl p,v,?_⟩
  intro o T _ _ _ _ _
  exact le_add_right (Nat.mul_le_mul_right _ (w.trans (Nat.le_add_left ..)))

theorem origin_limit (d : Level M) (p o : Atlas R V A) (T : Caps) (u : Log F) :
    (origin d).budget p o T u ≤ (volume T (delayFee M.conf) + maxDelay M.conf)*M.scale :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right ((assets_le ..).trans
    (volume_le (fun _ => card_image_le))) _)

end Line
end NR15.WP
