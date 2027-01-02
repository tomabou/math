import NR15.Line.Resume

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


theorem Visited.total (v : Visited J g box f₁ b i j w₀ w₁ root L n)
    (e : Descend J g w₀ s₀ a i k j m f₀ f₁)
    (g₁ : w₁.map.Next o) (f : M.bank o T) (h : box.Safe o T w₀.base)
    (u : M.allow o T (key f₁)) (s : Deferred J o T f₁) :
    box.Safe o T w₁.base ∧
    (ticks J k (m+1)+1+n+2)*M.scale + purse J g box o T w₁ + reportAt J box w₁ i m a f₁ ≤
      purse J g box o T w₀ + reportAt J box w₀ i k a f₁
    := by
  obtain ⟨x,y⟩ := v.paid _ _ g₁ f h u s
  refine ⟨x,?_⟩
  have t := ticks_fee J (show m+1 ≤ k from e.dec)
  have z := (levelFee_le J (box.log w₁.base) i (idOf f₁) a).trans_eq
    (extra_of_saved v.saved)
  have p := levelFee_ge J (box.log w₀.base) i (idOf f₁) a
  have c := lift_mono (v.motion _ e.low).grows J i
  simp only [reportAt,add_mul,one_mul]
  omega

theorem Visited.end (v : Visited J g box f₁ b i j w₀ w₁ root L n)
    (e : Descend J g w₀ s₀ a i k j m f₀ f₁)
    (r : Returned J g box f₁ a b i m w₁ w₂ root L l) :
    Returned J g box f₁ a b i k w₀ w₂ root L (ticks J k (m+1)+1+n+2+l) := by
  refine ⟨r.ready,r.saved,r.agree,(v.motion _ e.low).chain r.motion,r.touched,?_,fun j h =>
    (r.upper j h).trans ((v.motion _ (mem_pane.mp e.place).2.2).high j h)⟩
  intro o T g₁ f h u p s
  obtain ⟨x,y⟩ := v.total e (r.motion.next.trans g₁) f h u s
  obtain ⟨z,t⟩ := r.paid _ _ g₁ f x u p s
  refine ⟨z,?_⟩
  rw [add_mul];omega

theorem Visited.strike (v : Visited J g box f₁ b i j w₀ w₁ root L n)
    (e : Descend J g w₀ s₀ a i k j m f₀ f₁)
    (r : Rewarded J g box f₁ a b i m w₁ q l)
    (z : Strike sens J tariff chan box deck w₁ l₀ q root L a b l)
    (t : w₀.map.Agrees (key f₁) b) :
    Rewarded J g box f₁ a b i k w₀ q (ticks J k (m+1)+1+n+2+l) := by
  have w := v.motion _ e.low
  have u := w.next.trans r.next
  refine ⟨u,?_⟩
  intro o T h g₁ f s l₁ y a₀ i₀ d
  obtain ⟨P,v₁⟩ := z.hit
  have b₀ : Short R b h := v.saved.low.up l₁
  have white := (Award.full (Award.swap a₀) M.dag M.heads (Patron.funds f) v₁.swap b₀
    (t.later (u.trans g₁))).white
  obtain ⟨s₁,c⟩ := v.total e (r.next.trans g₁) f s white d
  have m := r.paid o T h g₁ f s₁ l₁ y a₀ i₀ d
  rw [w.frozen_eq] at m
  rw [add_mul];omega

end Line
end NR15.WP
