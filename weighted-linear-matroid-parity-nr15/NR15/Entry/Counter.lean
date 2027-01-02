import NR15.Entry.Success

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

open Line
namespace Pass
open Back (Film idOf ink key anchor active Carries ClearFilm Warm Settings Index Ready Shape reserve)
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Front.Job F)}
  {tariff : Rate (Back.State F X)}
variable {s₂ s₃ s₄ : Front.State F X} {result : Measure.Answer F}
  {ρ₀ : Rate (Front.State F X)} {m₀ m₁ : Msg F} {G₀ G₁ G₂ G₃ : Finset ℕ}
  {stack stack₁ stack₂ : Back.Context F} {u₃ : Y}
variable {via : CacheChan F Z} {z₀ z₁ z₂ : Z × Hub F}
  {mask₀ mask₁ : Caps → Prop} {seat : ℕ → Z × Hub F}
open Front (Book Fit Chief Query Step Sync Advance Order Tree Group Process Sent InClass
  minId upper lower standing childJobs trial jobs give refund ask proc connect repeatJob finish
  endCall nextCall labor allowance advanceSkip)
open Measure (row reverse trim secondVal)

variable {feed : Feed F X Z} {r₂ r₃ : Reply F}
  {fr : Back.Frame F} {b₀ b₁ b₂ : List (Back.Job F)}
  {e₀ e₁ e₂ : Back.State F X} {z₃ z₄ : StageB F X Z × Hub F}
variable {frames frames₁ frames₂ : List (Back.Frame F)}
  {l₃ l₄ : List (Front.Job F)}
variable {act₁ act₂ : Action F} {f₃ f₄ f₅ : Film F} {i₀ i₁ i₂ i₃ k₀ k₁ k₂ k₃ : ℕ}
open Measure (coeff split cut child left)
open Back (fed)
variable {fr₀ fr₁ : Back.Frame F}

variable {lim₀ lim₁ : ℕ} {st₀ : Back.Context F}
open Front (Direct Turn Protect remember)

open Issued (turned forward)

variable {g₀ g₁ g₂ : Book R V A sens}
open Front (fresh assign limit work save cell measured register keyAt)
open Log (Fresh)

variable {c₀ c₁ c₂ : Cabinet M sens Y}


theorem SoundAt.next (h : SoundAt J box p c₀) (v : Handling J chan box)
    (e : Apart J.top.start p q) : SoundAt J box q c₀ := by
  refine ⟨h.board,h.sync.later e.next,⟨h.dir.sent.later e.next,?_⟩,
      v.later h.ok (e.down J.gap),h.pool.later e⟩
  intro i t
  obtain ⟨a,b,r,x,y⟩ := h.dir.kept _ t
  exact ⟨a,b,e.next.link r,x,y.later e.next⟩

theorem lift_behavior (h : Lift J sens chan box tariff feed)
    (ρ₀ : Rate (Front.State F X)) : Behavior (above sens ρ₀ feed) (counter J sens box) := by
  refine ⟨stage_laws h.cache.laws,?_,fun u v => ⟨u.1.later v.next,u.2.next h.port v⟩,?_,?_⟩
  · intro p c u
    have r := h.port.passive u.2.ok
    have t := transparent (w₀:=c.point p (emptyReply F)) (box:=box) (J:=J)
      (sens:=sens) (tariff:=tariff) (stack:=pack []) r
    exact Front.relay_idle sens (h.cache.relay t c.hot)
  · intro p q c u v o T
    have t := h.port.cheaper u.2.ok (v.down J.gap) o T
    dsimp only [counter,Cabinet.credit,balance,escrow,purse,Cabinet.point]
    omega
  intro p c x y a b r L root u inq d
  obtain ⟨g,s,e⟩ := admit u.2 inq
  have laws := h.cache.laws
  by_cases t : minId s (ticket x) = minId s (ticket y)
  · let w := c.point p r
    have k : At J g box root L w := ⟨u.2.ok,e.dir,d⟩
    have f : Active J sens box ρ₀ feed w (pack []) c.hot s
        [ask F (ticket x) (ticket y)] w (pack []) c.hot s [] 1 :=
      Front.skip_step laws t
    exact .inl ⟨p,parked g s (c.log.send J.top x y) w c.hot,r,_,e.failure f laws,
      .refl ..,e.ignored u inq t,d,e.ok u inq (.refl p) k e.sync e.pool c.hot,rfl,
      e.skipFail u inq t⟩
  obtain ⟨v,m,w⟩ := engine (h.engine e.board.mat) (e.opened u inq d t) ρ₀
  rcases w [] with ⟨z,G,n,run,done⟩|⟨q,n,run,done⟩
  · have tie := done.tie
    rw [e.tagA u inq,e.tagB u inq] at tie
    have v₀ : Reserved J z.map v z.row :=
      Reserved.move (w₀:=c.point p r) e.pool done e.board.mat m
    exact .inl ⟨z.map,parked g v (c.log.send J.top x y) z G,z.out,_,e.failure run laws,
      done.shift.boundary,tie,done.ready.desk,e.ok u inq done.shift.next done.ready
        done.sync v₀ G,rfl,e.fail u inq m done⟩
  obtain ⟨z,t₁,r₁,j⟩ := e.success run laws
  exact .inr ⟨q,z,t₁,_,r₁,done.next,j,e.won u inq m.order done⟩

end Pass
end NR15.WP
