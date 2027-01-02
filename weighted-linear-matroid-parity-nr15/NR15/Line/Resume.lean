import NR15.Line.Novel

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

theorem Visited.restore (e : Visited J g box f₁ b i j (w₀.change r₀) w₁ root W n)
    (v : At J g box root L (w₁.change r₁)) :
    Visited J g box f₁ b i j w₀ (w₁.change r₁) root L n := by
  refine ⟨v,e.saved,e.tied,?_,e.paid⟩
  intro k t
  have h := e.motion k t
  exact ⟨h.toHistory,h.retain,h.high,h.free⟩

structure Descend (J : Zone D₀ X) (g : Front.Book R V A sens) (w : Point M Y)
    (s : Front.State F X) (a : Col F) (i k j m : ℕ) (x d : Film F) : Prop where
  cursor : pos sens J s w.row x d k = m+1
  loc : (g.panel i).2 m = j
  dec : m < k
  limit : m < g.weight i
  hit : a j ≠ 0
  place : j ∈ g.zone
  new : muted J.cfg.tall w.row d (chief s j) = false
  low : j < i
  prior : Past g w.map d i (m+1) a

namespace Trip

variable (tr : Trip J g box s₀ f₀ f₁ a b i k w₀ root L)
include tr

theorem descent (v : Match J g) (e : pos sens J s₀ w₀.row f₀ f₁ k = m+1) :
    ∃ j, Descend J g w₀ s₀ a i k j m f₀ f₁ := by
  have r := tr.survey v
  obtain ⟨u,h,t,f⟩ := r.found e
  have l := g.window.lists _ _ h
  have p := r.scanned
  unfold pos at e;rw [e] at p
  exact ⟨_,e,rfl,u,h,f,l,t,tr.low.index (mem_pane.mp l).1 f,p⟩

theorem childAt (e : Descend J g w₀ s₀ a i k j m f₀ f₁)
    (d : At J g box root W (w₀.change r₀)) :
    Visit J g box s₀ f₁ b i j (chief s₀ j) (w₀.change r₀) root W :=
  ⟨d,tr.sync,tr.pending,tr.member,tr.spares,e.place,e.low,rfl,e.new⟩

theorem resumed (v : Match J g) (e : Descend J g w₀ s₀ a i k j m f₀ f₁)
    (x : Visited J g box f₁ b i j w₀ w₁ root L n) :
    Trip J g box s₀ f₀ f₁ a b i m w₁ root L := by
  have y := x.motion _ e.low
  have h := (y.high i le_rfl).trans tr.inactive
  have r := x.motion (i+1) (Nat.lt_succ_of_lt e.low)
  refine ⟨x.ready,tr.sync.later y.next,tr.actor,tr.pure,tr.low,tr.top,tr.live,
    (e.prior.later y.next).skip ?_,e.limit.le,x.saved.pending,tr.member,
    r.free _ (v.bound tr.actor.mem) (Nat.ne_of_lt (Nat.lt_succ_self _)) h tr.empty,h,?_⟩
  · rw [e.loc];exact x.tied
  intro j c l b u
  exact y.free j (v.bound c.mem) b.ne u (tr.spares j c l b (y.retain.before u))

theorem touch (v : Match J g) (e : Descend J g w₀ s₀ a i k j m f₀ f₁) :
    Touch g w₀.map a b f₁ j :=
  ⟨at_tip e.place e.hit (v.lo.symm ▸ tr.pending.low) tr.pending.live,
    tr.pending.agree,e.prior.fork tr.pure tr.top e.limit e.loc⟩
end Trip

end Line
end NR15.WP
