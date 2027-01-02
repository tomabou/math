import NR15.Line.Existing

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

namespace Visit
variable (vs : Visit J g box s₀ f₁ b i j k w₀ root L)
include vs
theorem install (m : Match J g)
    (r : Returned J g box f₁ (g.val k) b k (J.cfg.initial k) w₀ w₁ root L n)
    (p : Bound J g box root L k f₁ w₁ w₂) :
    Visited J g box f₁ b i j w₀ w₂ root L (n+1) := by
  have u := p.high r.motion vs.lt
  refine ⟨p.ready,p.history.saved r.saved,(u.next.link vs.link).trans p.link,fun _ z => p.high r.motion (vs.low.trans_lt z),?_⟩
  intro o T g₁ f v c d
  have h : o.key k = o.key (key f₁) := by rw [←vs.tag];exact g₁.link p.link
  obtain ⟨t,y⟩ := r.paid o T (p.step.trans g₁) f v c (.inr ⟨vs.old m,h⟩) d
  have z : 0 < J.cfg.initial k → M.charged T k := by
    intro pos
    obtain ⟨l,j,a⟩ := vs.ready m pos
    have x := (p.step.trans g₁).link (r.touched l j a)
    exact Patron.funds f _ (vs.old m) _ (g.window.sub j) (h.trans x.symm)
      ((Front.Book.small vs.chief.mem).index (mem_pane.mp j).1 a)
  have eq : w₂.base = w₁.base := p.base
  have k := vs.cost m z
  have w := p.paid (o:=o) (T:=T)
  refine ⟨by rw [eq];exact t,?_⟩
  rw [add_mul,one_mul];omega

theorem success (m : Match J g) (v : active w₀.row k = false)
    (hit : Strike sens J tariff chan box deck w₀ l₀ q root L (g.val k) b n)
    (r : Rewarded J g box f₁ (g.val k) b k (J.cfg.initial k) w₀ q n) :
    Found J g box f₁ (g.val k) b j w₀ q n := by
  have t := vs.sync.named _ vs.chief.mem
  refine ⟨r.next,(t.as vs.link.symm).later r.next,?_⟩
  intro o T w f h a₀ d
  obtain ⟨P,e⟩ := hit.hit
  have y := Award.full a₀ M.dag M.heads (Patron.funds f) e
    ((Front.Book.small vs.chief.mem).up vs.low) (t.later (r.next.trans w))
  have l : M.charged T k := y _ (vs.old m) (by rw [vs.tag])
  have c := vs.cost m (fun _ => l)
  have k := r.paid o T j w f h (vs.lower m) ((Front.Book.small vs.chief.mem).up vs.low)
    a₀ (fun _ => l) d
  have u := frozen_step (J:=J) (T:=T) v (m.bound vs.chief.mem) (show _ < j+1 from Nat.lt_succ_of_le vs.low)
  omega

theorem novel (h₀ : Lab J g chan box tariff) (v : active w₀.row k = false)
    (deck : Deck F) (l : List (Job F))
    (x : Route J g chan box tariff s₀ (J.cfg.old k) f₁ (g.val k) b k
      (J.cfg.initial k) w₀ root L deck (bindAt (J.cfg.old k) f₁ :: l)) :
    Excursion J g chan box tariff s₀ f₁ b i j k w₀ root L deck l := by
  unfold Excursion
  rw [go,ite_eq_right (by simp [v])]
  rcases x with ⟨w,n,t,r⟩|⟨q,n,t,r⟩
  · have a := h₀.mat.shape.old vs.chief.mem vs.early
    obtain ⟨u,b,e⟩ := h₀.bind r.ready a.ticket
      (by rw [Settings.old,h₀.mat.shape.equal k vs.real vs.early];rfl)
      r.saved vs.chief.mem vs.member ((r.motion.high k le_rfl).trans v)
      ((vs.sync.named _ vs.chief.mem).later r.motion.next) r.agree (g.live _ vs.chief.mem)
      deck l
    exact .inl ⟨u,n+1,t.chain b h₀.port.laws,vs.install h₀.mat r e⟩
  exact .inr ⟨q,n,g.val k,t,vs.success h₀.mat v t r⟩
end Visit

end Line
end NR15.WP
